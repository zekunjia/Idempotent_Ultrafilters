module

public import Idempotent_Ultrafilters.LawSingleGeneric

/-! # Simultaneous agreement for all labels of one sheet

The enumeration is external. The only sets of requests needed by the
recurrence argument are finite, so the listing itself need not be a real
of either universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open Set ForcingName MeasureTheory Filter
open scoped Classical Topology

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ} (d : System N W v R)

theorem return_prefix (s : ℕ → Member d.B) (hx : X ∈ v) (b : ℕ) :
    ∀ᵐ y ∂d.law.toMeasure, ∃ m ∈ X, b ≤ m ∧ ∀ j < b, agrees (s j) m y := by
  let P := {y : Sheet d.B | ∃ m ∈ X, b ≤ m ∧ ∀ j < b, agrees (s j) m y}
  have hP : MeasurableSet P := by
    have e : P = ⋃ m ∈ X, ⋃ (_ : b ≤ m), ⋂ j ∈ Iio b, {y | agrees (s j) m y} := by
      ext y
      simp only [P,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_Iio,exists_prop]
    rw [e]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have large : ∀ᶠ k : ℕ in atTop, 1 - 1 / ((k : ℝ) + 1) ≤ d.law.toMeasure.real P := by
    filter_upwards [eventually_ge_atTop b] with k hk
    let F := (Finset.range k).image fun j => (s j).val
    have hf : ∀ a ∈ F, a ∈ d.B := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact (s i).property
    let o := origin d.model
    obtain ⟨E,fin,inc,cov⟩ := double_labels d.model d.labels_mem o.property F hf
    obtain ⟨n,t⟩ := exhausts_iff.mp (d.valid.2.2 E fin inc _ (mem_family.mpr hx) k) k
    have bound := d.reads.lower d.model d.universe_mem d.labels_mem d.sub d.charge d.valid
      (X := X) s o fin inc (fun j hj => cov _ (Finset.mem_image.mpr
        ⟨j,Finset.mem_range.mpr hj,rfl⟩)) (fun _ _ => mem_real) t
    rw [frac_diag] at bound
    change _ ≤ (d.table.val.map (side o)).real P
    rw [measureReal_def,Measure.map_apply (side_measurable o) hP]
    apply bound.trans
    refine measureReal_mono ?_ (measure_ne_top d.table.toMeasure _)
    rintro y ⟨m,_,km,mx,e⟩
    exact ⟨m,mx,hk.trans km,fun j hj => (e j (hj.trans_le hk)).1⟩
  have one : (1 : ℝ) ≤ d.law.toMeasure.real P := by
    simpa only [sub_zero] using le_of_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ))) large
  apply (mem_ae_iff_prob_eq_one hP).mpr
  apply le_antisymm prob_le_one
  simpa only [ENNReal.ofReal_one,ofReal_measureReal (measure_ne_top d.law.toMeasure P)] using
    ENNReal.ofReal_le_ofReal one

/-- A realizer for every row, not just for the rows used in a prescribed
sequence of tests. -/
def Agrees (y : Sheet d.B) (Y : Set ℕ) : Prop :=
  Y.Infinite ∧ ∀ t : Member d.B, ∃ b : ℕ, ∀ m ∈ Y, b ≤ m → agrees t m y

theorem agreement (hm : N.Countable) (hx : X ∈ v) :
    ∀ᵐ y ∂d.law.toMeasure, ∃ Y ⊆ X, d.Agrees y Y := by
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  obtain ⟨_,_,_,_,z,mz,_⟩ := realize_atlas d.model d.choice d.universe_mem d.hered
    d.labels_mem d.sub d.charge d.valid d.full
  let : Nonempty (Member d.B) := ⟨⟨z,mz⟩⟩
  obtain ⟨s,onto⟩ := exists_surjective_nat (Member d.B)
  filter_upwards [ae_all_iff.mpr (d.return_prefix s hx)] with y hy
  let F : Law.Tests := fun i _ m => y (.inr (s i,some m))
  let p : Law.Sample := (fun _ => false,fun i => y (.inr (s i,none)))
  have ok : ∃ Y ⊆ X, Law.Realizes F p Y := by
    apply Law.realizer_iff.mpr
    intro L fin
    obtain ⟨b,hb⟩ := fin.bddAbove
    obtain ⟨m,mx,km,e⟩ := hy (max b (L.sup id) + 1)
    have good : ∀ i ∈ L, F i p m = p.2 i := fun i hi => e i
      (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)))
    exact (Nat.lt_succ_of_le (le_max_left _ _)).not_ge (km.trans (hb ⟨mx,good⟩))
  obtain ⟨Y,sub,inf,r⟩ := ok
  refine ⟨Y,sub,inf,fun a => ?_⟩
  obtain ⟨i,rfl⟩ := onto a
  exact r i

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
