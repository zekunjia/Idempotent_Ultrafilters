module

public import Idempotent_Ultrafilters.MassChargeOps

/-! # Finite bounds for charges without definability of the indexing family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

variable {X A : V} {w : V → ℝ}

theorem Charge.finite_cover (hw : Charge M X w) (h : TransitiveZF M)
    {ι : Type*} {B : ι → V} (F : Finset ι) (mb : ∀ b ∈ F, B b ∈ M)
    (ma : A ∈ M) (sub : ∀ x ∈ A, ∃ b ∈ F, x ∈ B b) :
    w A ≤ ∑ b ∈ F, w (B b) := by
  classical
  induction F using Finset.induction_on generalizing A with
  | empty =>
    have e : A = ∅ := by
      ext x
      simp only [ZFSet.notMem_empty,iff_false]
      intro hx
      obtain ⟨_,m,_⟩ := sub x hx
      exact Finset.notMem_empty _ m
    rw [e,hw.empty h,Finset.sum_empty]
  | @insert b F hb ih =>
    have m := mb b (Finset.mem_insert_self _ _)
    rw [hw.split h ma m,Finset.sum_insert hb]
    refine add_le_add (hw.mono h (internal_inter h ma m) m (fun _ hx =>
      (ZFSet.mem_inter.mp hx).2)) (ih (fun c hc => mb c (Finset.mem_insert_of_mem hc))
        (internal_diff h ma m) ?_)
    intro x hx
    obtain ⟨xa,nb⟩ := ZFSet.mem_sdiff.mp hx
    obtain ⟨c,mc,xc⟩ := sub x xa
    exact ⟨c,(Finset.mem_insert.mp mc).resolve_left (by rintro rfl; contradiction),xc⟩

theorem small_cover {ι : Type*} [Finite ι] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (_h : TransitiveZF M) (v : V → ℝ), Charge M X v →
      ∀ (A : V) (B : ι → V), A ∈ M → (∀ b, B b ∈ M) →
      (∀ x ∈ A, ∃ b, x ∈ B b) → (∀ b, v (B b) < δ) → v A < ε := by
  let _ := Fintype.ofFinite ι
  let n := Fintype.card ι
  let δ := ε / ((n : ℝ) + 1)
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,fun h v hv A B ma mb sub bd => ?_⟩
  apply lt_of_le_of_lt (hv.finite_cover h (B := B) Finset.univ (fun b _ => mb b) ma
    (fun x hx => (sub x hx).imp (fun _ p => ⟨Finset.mem_univ _,p⟩)))
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun b _ => (bd b).le))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (n : ℝ) * δ < ε
  have eq : δ * ((n : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end Idempotent_Ultrafilters.Universe.Mass
