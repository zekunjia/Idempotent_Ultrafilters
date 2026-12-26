module

public import Idempotent_Ultrafilters.CutNames

/-!
# Small names for families of reals and of pairs of reals

All power sets here are computed in the larger forcing extension.
The power set of the natural numbers bounds the reals; two more
power sets accommodate Kuratowski ordered pairs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M D : Set V} {K : V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P}

theorem core_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) :
    S.CoreValue D G (family (reals (S.ext G))) :=
  S.core_power e h hs hg (S.core_ground e h hs hg e.core.infinity)
    (reals_mem (S.generic_extension h hg)) (fun _ => mem_internal_power)

theorem core_real_family (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) {A : V}
    (ha : A ∈ S.ext G) (hc : ∀ z ∈ A, ∃ a : Set ℕ, real a = z) :
    S.CoreValue D G A := by
  apply S.core_subset e h hs hg (S.core_reals e h hs hg) ha
  intro z hz
  exact mem_internal_power.mpr
    ⟨(S.generic_extension h hg).transitive ha hz,subset_omega_iff.mpr (hc z hz)⟩

theorem core_pair_family (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) {A : V}
    (ha : A ∈ S.ext G) (hc : ∀ z ∈ A, ∃ a b : Set ℕ, ZFSet.pair (real a) (real b) = z) :
    S.CoreValue D G A := by
  have hN := S.generic_extension h hg
  obtain ⟨X,hx,ex⟩ := hN.power _ (reals_mem hN)
  obtain ⟨Y,hy,ey⟩ := hN.power _ hx
  have xsmall := S.core_power e h hs hg (S.core_reals e h hs hg) hx ex
  apply S.core_subset e h hs hg (S.core_power e h hs hg xsmall hy ey) ha
  intro z hz
  have hm := hN.transitive ha hz
  refine (ey z).mpr ⟨hm,?_⟩
  intro u hu
  have hu' := hN.transitive hm hu
  refine (ex u).mpr ⟨hu',?_⟩
  intro t ht
  refine mem_internal_power.mpr ⟨hN.transitive hu' ht,?_⟩
  obtain ⟨a,b,rfl⟩ := hc z hz
  rw [ZFSet.pair,ZFSet.mem_pair] at hu
  rcases hu with rfl | rfl
  · rw [ZFSet.mem_singleton] at ht
    exact ht.symm ▸ real_subset_omega a
  · rcases ZFSet.mem_pair.mp ht with rfl | rfl
    · exact real_subset_omega a
    · exact real_subset_omega b

end Idempotent_Ultrafilters.Universe.Site
