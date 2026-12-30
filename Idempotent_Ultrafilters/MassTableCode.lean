module

public import Idempotent_Ultrafilters.MassShiftLimit
public import Idempotent_Ultrafilters.TransferExtraMarginal

/-! # Reading the ground table from one family of rational cuts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open scoped Topology Classical symmDiff

variable {N W : Set V} {v : Mixed.Family} {R X A : Set ℕ}
  (d : System N W v R) (c : Word ≃ ℕ) (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512


namespace System

/-- The same internal assignment prices all finite observations whose
truth does not use a changing row approximation. -/
theorem fixed_mass (A : Set (Board N d.B)) (ha : IsClopen A) {Y : V}
    (ey : ∀ n, ZFSet.sep (fun x => board N d.H d.B n x ∈ A) (world N d.H) = Y) :
    Y ∈ d.stage.C ∧ d.table.toMeasure.real A = d.w Y := by
  constructor
  · rw [← ey 0]
    exact (active_alg d.model d.universe_mem d.labels_mem).clopen _
      (board_active d.model d.universe_mem d.labels_mem d.sub d.valid 0) A ha
  · exact tendsto_nhds_unique (d.reads A ha)
      (tendsto_const_nhds.congr' (.of_forall fun n => congrArg d.w (ey n).symm))

theorem lift_price (h : TransitiveZF W) (inc : N ⊆ W) :
    ∃ p : V → ℝ, Internal W p ∧ ∀ Y ∈ d.stage.C, p Y = d.w Y := by
  obtain ⟨L,mL,e⟩ := Internal.code d.charge.coded d.model d.stage.alg.family
  let p := fun Y => if Y ∈ d.stage.C then d.w Y else 0
  have eq : ∀ Y ∈ d.stage.C, p Y = d.w Y := fun _ hy => ite_eq_left hy
  refine ⟨p,?_,eq⟩
  refine Internal.of_code (w := p) h (inc d.stage.alg.family) (inc mL)
    ?_ ?_ (fun _ hy => ite_eq_right hy)
  · intro Y hy i j
    simp only [p,ite_eq_left hy,e _ hy]
  · intro Y hy
    simp only [p,ite_eq_left hy]
    exact (d.charge.coded (Term.param (d.model.transitive d.stage.alg.family hy))).nonneg
      Fin.elim0 (fun i => Fin.elim0 i)

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
