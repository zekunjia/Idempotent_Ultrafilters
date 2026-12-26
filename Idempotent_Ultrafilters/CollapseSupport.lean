module

public import Idempotent_Ultrafilters.CollapseReading
public import Idempotent_Ultrafilters.CollapseStable
public import Idempotent_Ultrafilters.CollapseFlip

/-! # Parameters with names fixed below a bounded stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {K a R : V} {G : Set (P K)} {D : Set V}

theorem reads_fixed {f : P K ≃o P K} (hf : FixedBelow a f) (i : V) :
    Reads a R (f '' G) i ↔ Reads a R G i := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hs,hi,he⟩
    have e := f.injective (hf (f p) hs)
    exact ⟨f p,by rwa [e],hs,hi,he⟩
  · rintro ⟨p,hp,hs,hi,he⟩
    exact ⟨p,⟨p,hp,hf _ hs⟩,hs,hi,he⟩

theorem stable_reals (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (A : Set ℕ)
    (ha : A ∈ reals ((site h e.height).ext G)) :
    Stable (site h e.height) G (real A) := by
  obtain ⟨a,h₁,B,hb,he⟩ := bit_book e h hc hg ha
  obtain ⟨c,hc',ec⟩ := read_name h e.height (h.transitive e.height h₁) hb
  refine ⟨a,h₁,c,hc',ZFSet.ext (fun i => (ec G hg.1.inhabited i).trans (he i).symm),?_⟩
  intro f hf
  exact ZFSet.ext fun i =>
    (ec _ (hg.1.inhabited.image f) i).trans ((reads_fixed hf i).trans (he i).symm)

theorem stable_seed (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {x : V}
    (hx : x ∈ (site h e.height).ext G ∩ seedParams ((site h e.height).ext G)) :
    Stable (site h e.height) G x :=
  stable_parameter e h hg (stable_reals e h hc hg) hx

theorem force_neighborhood {P : Type} [Preorder P] (S : Site M P) (h : TransitiveZF M)
    {H : Set P} (hg : S.GroundGeneric H) {n : ℕ} (φ : Formula n) {a : Env n}
    (ha : ∀ i, a i ∈ M) :
    ∃ p ∈ H, ∀ J, S.GroundGeneric J → p ∈ J →
      (φ.sat (S.ext J) (fun i => S.value J (a i)) ↔ φ.sat (S.ext H) (fun i => S.value H (a i))) := by
  by_cases ht : φ.sat (S.ext H) (fun i => S.value H (a i))
  · obtain ⟨p,hp,e⟩ := (S.truth h hg φ ha).mp ht
    exact ⟨p,hp,fun J hj he => iff_of_true ((S.truth h hj φ ha).mpr ⟨p,he,e⟩) ht⟩
  · obtain ⟨p,hp,e⟩ := (S.truth h hg φ.neg ha).mp ht
    exact ⟨p,hp,fun J hj he => iff_of_false ((S.truth h hj φ.neg ha).mpr ⟨p,he,e⟩) ht⟩

end Collapse

end Idempotent_Ultrafilters.Universe
