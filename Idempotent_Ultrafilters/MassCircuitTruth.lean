module

public import Idempotent_Ultrafilters.MassCircuitLayout

/-! # Correctness of the compiled Boolean and oracle instructions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law.Orbit

set_option synthInstance.maxSize 512

variable {c : Word ↪ ℕ} {C : Listing}

namespace Presentation

variable (L : Presentation N W c C) (d : System N W v R)

theorem meaning (i k : ℕ) :
    d.Meaning (readAt ((L.program i).values d) k) (L.outcome d i k) := by
  induction k using (L.program i).founded.induction with
  | h k ih =>
    rw [(L.program i).result d k,step]
    split
    · rename_i hz
      apply d.visible_empty.meaning.congr
      exact Eventually.of_forall fun y =>
        iff_of_false (notMem_empty _) (L.empty _ _ hz (sample c (L.labels d) y))
    split
    · exact L.atom_outcome d i k ‹_›
    split
    · rename_i he
      let P := L.program i
      have a (m) : d.Meaning (readAt (inputs P.raw k (P.values d)) m)
          (L.outcome d i (port P.raw k m)) := by
        rw [input_at]
        exact ih _ ⟨le_of_eq he.symm,m,rfl⟩
      apply (System.Meaning.merge (inputs_mem d.model P.inside (P.values_mem d) k) a).compl.congr
      apply Eventually.of_forall
      intro y
      rw [mem_compl_iff,mem_iUnion]
      exact (L.nor _ _ he (sample c (L.labels d) y)).symm
    · apply L.oracle_outcome
      omega

theorem interprets : Interprets d.law c (L.labels d) C.tests := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro m
  have a := (System.Visible.row d (L.labels d i) m).meaning
  unfold labels at a
  rw [(L.program i).tag_row d] at a
  filter_upwards [(L.meaning d i _).unique a] with y hy
  have hc : Consistent C (sample c (L.labels d) y).2 := by
    intro a b e
    simp only [sample,L.coherent d a b e]
  exact Bool.eq_iff_iff.mpr ((L.test i m (sample c (L.labels d) y) hc).symm.trans hy)

end Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
