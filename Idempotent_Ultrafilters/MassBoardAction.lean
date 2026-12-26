module

public import Idempotent_Ultrafilters.MassBoundSupply

/-! # Simultaneous translation invariance of the entire table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open MeasureTheory Filter
open scoped symmDiff Topology

variable {N W : Set V} {H B : V} {v : Mixed.Family} {R : Set ℕ}

/-- All coordinates at a given shift move together, including the
finite approximations, not just the final labels. -/
def move (h : TransitiveZF N) (a : Member (masks N)) (b : Board N B) : Board N B :=
  fun p => b (⟨p.1.val ∆ a.val,mask_xor h p.1.property a.property⟩,p.2)

theorem move_continuous (h : TransitiveZF N) (a : Member (masks N)) :
    Continuous (move (B := B) h a) :=
  continuous_pi fun _ => continuous_apply _

theorem move_board (h : TransitiveZF N) (a : Member (masks N)) (i : ℕ) (x : V) :
    move h a (board N H B i x) = board N H B i (turn N H a.val x) := by
  funext p
  exact congrArg (fun y => read N H B i y p.2)
    (turn_comp h p.1.property a.property x).symm

theorem System.stationary (d : System N W v R) (a : Member (masks N)) :
    d.table.map (move d.model a) = d.table := by
  let h := d.model
  apply Law.Cube.ext
  intro A ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique ?_ (d.reads A ha)
  have m : Measurable (move (B := d.B) h a) := Measurable.of_eval fun _ => measurable_pi_apply _
  change Tendsto _ _ (𝓝 ((d.table.val.map (move h a)) A).toReal)
  rw [Measure.map_apply m (Law.Cube.measurable ha)]
  refine (d.reads _ (ha.preimage (move_continuous h a))).congr' (Eventually.of_forall ?_)
  intro i
  have act := (active_alg h d.universe_mem d.labels_mem).clopen _
    (board_active h d.universe_mem d.labels_mem d.sub d.valid i) A ha
  refine Eq.trans (congrArg d.w ?_) (d.valid.1 _ a.property _ act)
  ext x
  simp only [ZFSet.mem_sep,mem_inverse,mem_preimage,move_board]
  exact and_congr_right fun hx =>
    (and_iff_right (turn_into h d.universe_mem a.property x hx)).symm

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
