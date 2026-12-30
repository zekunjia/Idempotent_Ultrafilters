module

public import Idempotent_Ultrafilters.RegularLebesgueExhaustion
import all Idempotent_Ultrafilters.RegularLebesgueApproximation

/-! # From coded Borel hulls back to internal dyadic regularity

A real code for a Gδ yields an increasing compact exhaustion of
its complement. Exhaust both sides in parallel and use continuity
from below to recover the uniform finite-level bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set MeasureTheory Filter
open scoped Topology Classical

variable {M : Set V} {A : Mixed.Family} {F G : Set (ℕ → Bool)}

theorem coded_closed (h : TransitiveZF M) (dc : DependentChoice M) (c : CodedG M Fᶜ) :
    ∃ K : ℕ → Mixed.Family, (∀ j, Closed M (K j)) ∧
      Monotone (fun j => body (K j)) ∧ (⋃ j, body (K j)) = F := by
  obtain ⟨r,mr,e⟩ := c
  refine ⟨cutoff M r,cutoff_closed h mr,stages M r,?_⟩
  ext x
  rw [exhaust h dc mr,e,mem_compl_iff,not_not]

theorem bits_onto (X : Set ℕ) : ∃ x : ℕ → Bool, bits x = X := by
  refine ⟨fun i => Decidable.decide (i ∈ X),?_⟩
  ext i
  simp [bits]

private theorem large_stage {L : ℕ → Set (ℕ → Bool)} (mono : Monotone L)
    (all : (⋃ j, L j) = Gᶜ ∪ F) (null : coin (G \ F) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ j, 1 - ε < coin.real (L j) := by
  have full : coin (⋃ j, L j) = coin univ := by
    apply measure_eq_measure_of_null_sdiff (subset_univ _)
    rw [all,sdiff_eq,univ_inter,compl_union,compl_compl,← sdiff_eq]
    exact null
  have t := tendsto_measure_iUnion_atTop (μ := coin) mono
  have a := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp t
  rw [full,measure_univ,ENNReal.toReal_one] at a
  exact (a.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) he))).exists

theorem BorelHulls.regular (d : BorelHulls M A F G) (h : TransitiveZF M)
    (dc : DependentChoice M) : Regular M A := by
  obtain ⟨P,cP,mP,hP⟩ := coded_closed h dc d.lowerCode
  obtain ⟨N,cN,mN,hN⟩ := coded_closed h dc (F := Gᶜ) (by rw [compl_compl]; exact d.upperCode)
  let L (n : ℕ) := body (N n) ∪ body (P n)
  have mono : Monotone L := fun _ _ ij => union_subset_union (mN ij) (mP ij)
  have all : (⋃ j, L j) = Gᶜ ∪ F := by
    rw [← hN,← hP]
    ext x
    simp only [L,mem_iUnion,mem_union,exists_or]
  intro ε he
  obtain ⟨j,dj⟩ := large_stage mono all d.null he
  let K (b : Bool) := if b then P j else N j
  refine ⟨K,fun b => ?_,?_,fun n => dj.trans_le (below K n)⟩
  · cases b
    · exact cN j
    · exact cP j
  intro b X
  obtain ⟨x,rfl⟩ := bits_onto X
  intro hx
  cases b
  · have m := (cN j).2.1 hx
    have u : x ∈ Gᶜ := hN ▸ mem_iUnion.mpr ⟨j,((cN j).mem_body m).mpr hx⟩
    exact iff_of_false (fun a => u (d.outside x m a)) Bool.false_ne_true
  · have m := (cP j).2.1 hx
    have u : x ∈ F := hP ▸ mem_iUnion.mpr ⟨j,((cP j).mem_body m).mpr hx⟩
    exact iff_of_true (d.inside x m u) rfl

theorem regular_iff (h : TransitiveZF M) (dc : DependentChoice M)
    (ma : family A ∈ M) : Regular M A ↔ ∃ F G, BorelHulls M A F G := by
  constructor
  · intro r
    obtain ⟨_,_,_,_,d⟩ := envelopes h dc ma r
    exact ⟨_,_,d⟩
  · rintro ⟨_,_,d⟩
    exact d.regular h dc

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
