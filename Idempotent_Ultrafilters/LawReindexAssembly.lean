module

public import Idempotent_Ultrafilters.LawReindexChoice
public import Idempotent_Ultrafilters.LawReindexStack

/-! # Internal assembly of countably many event witnesses

The same program contains both the oracle for a sequence of events
and its countable NOR. The external observation sets are not used as
parameters when choosing or stacking the ground instructions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express

open ForcingName Set MeasureTheory Filter Circuit

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {d : System N W v R}

theorem assemble {x : ℕ → V} (mx : omegaGraph x ∈ N) {P : ℕ → Set (Sheet d.B)}
    (m : ∀ i, d.Meaning (x i) (P i)) (a : ∀ i, d.Express (P i)) :
    ∃ Q : Program N, (∀ i, d.Meaning (row N (coords N d.H) (Q.tag d).val i) (P i)) ∧
      d.Meaning (readAt (Q.values d) 1) (⋃ i, P i)ᶜ := by
  obtain ⟨f,k,mf,mk,q⟩ := choose mx m a
  obtain ⟨Q,op,same,eq⟩ := Program.stack d.model f k mf mk
  have port_read (i) : d.Meaning (readAt (Q.values d) (port Q.raw 0 i)) (P i) := by
    rw [((eq i).agree (Q.result d) ((f i).result d) Q.founded).1]
    exact q i
  refine ⟨Q,fun i => by rw [Q.tag_row d]; exact port_read i,?_⟩
  rw [Q.result d 1,Circuit.step,op]
  simp only [OfNat.ofNat_ne_zero,ite_false,ite_true]
  apply Meaning.compl
  apply Meaning.merge (inputs_mem d.model Q.inside (Q.values_mem d) 1)
  intro i
  rw [input_at,← same]
  exact port_read i

theorem nor (x : ℕ → V) (mx : omegaGraph x ∈ N) (P : ℕ → Set (Sheet d.B))
    (m : ∀ i, d.Meaning (x i) (P i)) (a : ∀ i, d.Express (P i)) :
    d.Express (⋃ i, P i)ᶜ := by
  obtain ⟨Q,_,e⟩ := assemble mx m a
  exact ⟨Q,1,e⟩

/-- If a new oracle has the same rows as the original label modulo
null sets, their answer coordinates agree almost surely. -/
theorem answer (hm : N.Countable) (hv : univ ∈ v) (a : Member d.B) (Q : Program N)
    (e : ∀ i, d.Meaning (row N (coords N d.H) (Q.tag d).val i)
      {y | y (.inr (a,some i)) = true}) :
    d.Express {y | y (.inr (a,none)) = true} := by
  have match_rows := ae_all_iff.mpr fun i =>
    (e i).unique (Visible.row d (Q.tag d) i).meaning
  have yes : d.Express {y | y (.inr (Q.tag d,none)) = true} := by
    refine ⟨Q,0,?_⟩
    have h : 3 ≤ opcode Q.raw 0 := Q.root
    rw [Q.result d 0,Circuit.step,ite_eq_right (show opcode Q.raw 0 ≠ 0 by omega),
      ite_eq_right (show opcode Q.raw 0 ≠ 1 by omega),
      ite_eq_right (show opcode Q.raw 0 ≠ 2 by omega)]
    exact (d.answer_visible (Q.tag d)).meaning
  apply yes.congr
  filter_upwards [d.profile hm hv,match_rows] with y p same
  have r : d.data y a = d.data y (Q.tag d) := Set.ext same
  exact (p.1.answer _).symm.trans ((iff_of_eq (congrArg (· ∈ d.affirmative y) r.symm)).trans
    (p.1.answer _))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express
