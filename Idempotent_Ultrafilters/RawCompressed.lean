module

public import Idempotent_Ultrafilters.RawAlignment
public import Idempotent_Ultrafilters.UniverseCompress
public import Idempotent_Ultrafilters.UniverseMaps

/-! # Preserving idempotence under binary compression -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set Binary

variable {k f : ℕ → ℕ} {U : Mixed.Family} {G : Set (Reservoir M)}

theorem squeeze_free (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hk : MapCode M k) (hg : Generic G)
    (hp : Projection M U (genericFamily G) (low ∘ squeeze k)) :
    Mixed.FreeOn (reals M) (pushFamily M (squeeze k) U) := by
  apply push_free h hu (squeeze_mem h hk)
  intro n hn
  have tail := (hp _ (tail_mem_reals h (low n + 1))).mpr ((hg.base h).tails _)
  obtain ⟨i,hi,he⟩ := free_disjoint hu hn tail
  change squeeze k i = n at hi
  change low n + 1 ≤ low (squeeze k i) at he
  rw [hi] at he
  exact Nat.not_succ_le_self _ he

theorem squeeze_law (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hk : Monotone k) (hg : Generic G)
    (hp : Projection M U (genericFamily G) (low ∘ squeeze k)) :
    ∀ i, ∃ A ∈ U, ∀ j ∈ A, squeeze k (j + i) = squeeze k j + squeeze k i := by
  intro i
  by_cases hi : i = 0
  · exact ⟨_,hu.univ,fun _ _ => by simp [hi,squeeze]⟩
  have tail := (hp _ (tail_mem_reals h (k (high i)+1))).mpr ((hg.base h).tails _)
  refine ⟨_,hu.inter (positive_numbers h hu) tail,fun j hj => ?_⟩
  have hj' : j ≠ 0 := Nat.ne_of_gt hj.1
  apply squeeze_add hk hi hj'
  have he : k (high i)+1 ≤ low (squeeze k j) := hj.2
  rwa [squeeze_low hk hj'] at he

theorem push_name (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    (hf : MapCode M f) (hi : Function.Injective f) (hk : MapCode M k) :
    ∃ y ∈ M, ∀ G, Generic G →
      readFamily h y G = pushFamily M k (readFamily h x (pushed f G)) := by
  have ha := preimage_term h hk ((first M 0).toReal h)
  have ht := (OpenTest.read h hx ha).premap h hf (fun _ => push_generic h hf hi)
  obtain ⟨y,hy,he⟩ := represent h
    (Q := fun A G => k ⁻¹' A ∈ readFamily h x (pushed f G)) ht
  refine ⟨y,hy,fun G hg => Set.ext fun A => ?_⟩
  change real A ∈ (reservoirSite h).value G y ↔ _
  rw [he G hg,mem_family]
  rfl

theorem push_project (h : TransitiveZF M) (b : ℕ → ℕ) (hb : MapCode M b)
    (hp : Projection M U (genericFamily G) (b ∘ k)) :
    Projection M (pushFamily M k U) (genericFamily G) b :=
  fun _ ha => (and_iff_right (preimage_real h hb ha)).trans (hp _ ha)

end Idempotent_Ultrafilters.Universe
