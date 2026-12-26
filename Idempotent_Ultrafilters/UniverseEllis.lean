module

public import Idempotent_Ultrafilters.UniverseAbsorb
public import Idempotent_Ultrafilters.UniverseChains
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-!
# Free idempotents from internal choice

Both uses of maximality concern sets in the universe. The two families of
candidates, their nonempty chain unions and the filters used in testing
maximality are constructed there. There is no requirement that an arbitrary
external chain have an upper bound in the universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {F : Mixed.Family}

theorem extend (h : TransitiveZF M) (hc : Picks M)
    (hm : family F ∈ M) (hf : FreeBase (reals M) F) :
    ∃ U, family U ∈ M ∧ FreeBase (reals M) U ∧ F ⊆ U ∧ Mixed.FreeOn (reals M) U := by
  have hp : Definable M fun v : Env 1 => F ⊆ FilterTest.members (v 0) := by
    apply (FilterTest.forallReal h (fun v : Env 1 => fun X =>
      real X ∈ family F → real X ∈ v 0)
      ((((first M 1).toReal h).mem (Term.param hm)).imp
        (((first M 1).toReal h).mem (first M 0).weaken))).congr
    exact fun _ _ => ⟨fun p _ ha => p _ (hf.subset ha) (mem_family.mpr ha),
      fun p _ _ e => p (mem_family.mp e)⟩
  obtain ⟨A,ha,he⟩ := base_max_domain (P := fun U => F ⊆ U) h hp
  have hn : ∃ x, x ∈ A := ⟨_,(he _).mpr ⟨hm,F,rfl,hf,Set.Subset.rfl⟩⟩
  obtain ⟨x,hx,hmax⟩ := inclusion_max h hc ha hn (fun C hC hs ne hl =>
    (he _).mpr ⟨h.unions C hC,extension_chain h hC ne hl
      (fun _ e => ((he _).mp (hs e)).2)⟩)
  obtain ⟨hu,U,rfl,hb,hs⟩ := (he _).mp hx
  refine ⟨U,hu,hb,hs,decide h hu hb ?_⟩
  intro G hg hG hext
  exact family_sub.mp (hmax _ ((he _).mpr ⟨hg,G,rfl,hG,hs.trans hext⟩)
    (family_sub.mpr hext))

theorem maximal_stable (h : TransitiveZF M) (hc : Picks M) :
    ∃ F, family F ∈ M ∧ FreeBase (reals M) F ∧ Stable F ∧ MaximalStable M F := by
  obtain ⟨A,ha,he⟩ := base_max_domain (P := Stable) h (stable_def h (first M 0))
  obtain ⟨B,hb,hf,hs⟩ := tail_base h
  have hn : ∃ x, x ∈ A := ⟨_,(he _).mpr ⟨hb,B,rfl,hf,hs⟩⟩
  obtain ⟨x,hx,hmax⟩ := inclusion_max h hc ha hn (fun C hC hs ne hl =>
    (he _).mpr ⟨h.unions C hC,stable_chain h hC ne hl
      (fun _ e => ((he _).mp (hs e)).2)⟩)
  obtain ⟨hm,F,rfl,hb',hs'⟩ := (he _).mp hx
  refine ⟨F,hm,hb',hs',?_⟩
  intro G hg hG ht hext
  exact family_sub.mp (hmax _ ((he _).mpr ⟨hg,G,rfl,hG,ht⟩) (family_sub.mpr hext))

theorem InternalChoice.idempotent (hc : InternalChoice M) (h : TransitiveZF M) :
    HasIdempotent M := by
  obtain ⟨F,hfm,hf,hs,hx⟩ := maximal_stable h (hc.picks h)
  obtain ⟨U,hm,hu,he,hd⟩ := extend h (hc.picks h) hfm hf
  obtain rfl := maximal_eq h hfm hf hs hx hm hu he hd
  exact ⟨F,hfm,hd,fun A ha => ⟨hs A,fun ht => absorbs h hfm hf hs hx hm hu he ⟨ha,ht⟩⟩⟩

end Idempotent_Ultrafilters.Universe
