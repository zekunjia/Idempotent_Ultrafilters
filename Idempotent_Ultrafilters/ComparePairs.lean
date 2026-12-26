module

public import Idempotent_Ultrafilters.CompareInside

/-! # Joint generics through two prescribed conditions of a small site -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

/-- The two generic filters are obtained as projections of one product
generic in the full collapse extension, not chosen independently. -/
theorem product_in (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) {I : Type} [Preorder I]
    (T : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    {A : V} (hA : A ∈ D) (sub : T.carrier ⊆ A) (p q : I) :
    let W := (site h e.height).ext G
    ∃ F, (T.prod T (stage_zf e h hg ha)).GroundGeneric F ∧ (p,q) ∈ F ∧
      T.labels (Prod.fst '' F) ∈ W ∧ T.labels (Prod.snd '' F) ∈ W := by
  exact product_below e h hc hg ha (stage_zf e h hg ha) Set.Subset.rfl T hA sub p q

end Idempotent_Ultrafilters.Universe.Collapse
