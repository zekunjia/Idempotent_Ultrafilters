module

public import Idempotent_Ultrafilters.MathiasCollapse

/-! # Joint generics over a domain contained in a bounded stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

/-- The two generic filters are obtained as projections of one product
generic in the full collapse extension, not chosen independently. -/
theorem product_below (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    {B : Set V} (hb : TransitiveZF B)
    (below : B ⊆ (site h (h.transitive e.height ha)).ext (trace a G))
    {I : Type} [Preorder I] (T : Site B I)
    {A : V} (hA : A ∈ D) (sub : T.carrier ⊆ A) (p q : I) :
    let W := (site h e.height).ext G
    ∃ F, (T.prod T hb).GroundGeneric F ∧ (p,q) ∈ F ∧
      T.labels (Prod.fst '' F) ∈ W ∧ T.labels (Prod.snd '' F) ∈ W := by
  intro W
  let S := site h (h.transitive e.height ha)
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have incl := trace_subset h e.height (h.transitive e.height ha) hg
  have hw := (site h e.height).generic_extension h hg
  have hd := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have hn := stage_zf e h hg ha
  let U := T.prod T hb
  let R := U.rebase hb hn below
  obtain ⟨C,hC,eC⟩ := e.cross h hA hA
  have bound : U.carrier ⊆ C := by
    intro z hz
    obtain ⟨r,rfl⟩ := (U.elements _).mp hz
    exact (eC _).mpr ⟨_,sub (T.point r.1),_,sub (T.point r.2),rfl⟩
  have small := S.core_subset e h (e.carrier h ha) tg
    (S.core_ground e h (e.carrier h ha) tg hC) R.inside bound
  obtain ⟨F,hF,hpq,hl,_⟩ := S.generic_over_stage e h (e.carrier h ha) tg hw incl
    (fun _ hx => core_small e h hc hg hx) hd R small (p,q)
  have gen : U.GroundGeneric F := ⟨hF.1,fun E he de => hF.2 E (below he) de⟩
  exact ⟨F,gen,hpq,(T.prod_labels_iff T hb gen.1 hw (below.trans incl)).mp hl⟩

end Idempotent_Ultrafilters.Universe.Collapse
