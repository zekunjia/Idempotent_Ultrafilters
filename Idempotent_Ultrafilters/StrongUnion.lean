module

public import Idempotent_Ultrafilters.StrongUnionBase
public import Idempotent_Ultrafilters.StrongSize

/-! # Closure under unions of small internal families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {K : V}

theorem StrongLimit.small_union (e : StrongLimit M K) (h : TransitiveZF M)
    (hc : InternalChoice M) {F : V} (hf : F ∈ M) (hs : BelowSize M K F)
    (he : ∀ X ∈ F, BelowSize M K X) : BelowSize M K (ZFSet.sUnion F) := by
  obtain ⟨b,hb,u,ht,hu⟩ := e.bound_family h hc hf hs he
  obtain ⟨a,ha,g,hg,hv,hc'⟩ := hs
  obtain ⟨Y,hy,hY,hp⟩ := e.product h ha hb
  obtain ⟨f,hf',hf'',cover⟩ := StrongLimit.pair_cover h hf (h.transitive e.mem ha)
    (h.transitive e.mem hb) hg hv hc' ht hu hy hp
  exact BelowSize.of_cover h hY hf' hf'' cover

end Idempotent_Ultrafilters.Universe
