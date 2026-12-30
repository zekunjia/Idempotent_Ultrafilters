module

public import Idempotent_Ultrafilters.IntermediateOrder
public import Idempotent_Ultrafilters.GenericSums
public import Idempotent_Ultrafilters.OrderedIdempotent

/-!
# Free idempotents and finite sums over intermediate models

The reservoir extension of the intermediate model has a free idempotent.
This idempotent is not even a Rudin–Keisler image of a finite sum of the
generic ultrafilter. In particular no permutation in the extension carries
such a sum to it.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] (S : Site M P)
    {G : Set P} {H : Set (Reservoir N)}

/-- The intermediate model need not have a well-order of the reals or
even a free ultrafilter of its own. -/
theorem intermediate_idempotent (h : TransitiveZF M) (hc : InternalChoice M)
    (hs : SmallSet M S.carrier) (hg : S.GroundGeneric G)
    (hn : TransitiveZF N) (dc : DependentChoice N)
    (lo : M ⊆ N) (hi : N ⊆ S.ext G) (hv : Generic H) :
    let E := (reservoirSite hn).ext H
    OrdersReals E ∧ HasIdempotent E := by
  have order := S.intermediate_order h (hc.wellOrder h (reals_mem h)) hs hg hn dc lo hi hv
  exact ⟨order,order.idempotent (hv.adjoins hn dc).zf⟩

/-- No positive finite sum of the generic ultrafilter is idempotent.
One free idempotent lies simultaneously outside the Rudin–Keisler images
of all these sums. -/
theorem intermediate_sums (h : TransitiveZF M) (hc : InternalChoice M)
    (hs : SmallSet M S.carrier) (hg : S.GroundGeneric G)
    (hn : TransitiveZF N) (dc : DependentChoice N)
    (lo : M ⊆ N) (hi : N ⊆ S.ext G) (hv : Generic H) :
    let E := (reservoirSite hn).ext H
    let sum := finiteSum (reals E) (genericFamily H)
    (∀ n > 0, family (sum n) ∈ E ∧ Mixed.FreeOn (reals E) (sum n) ∧
      ¬ Mixed.IdempotentOn (reals E) (sum n)) ∧
    ∃ q, family q ∈ E ∧ Mixed.FreeOn (reals E) q ∧ Mixed.IdempotentOn (reals E) q ∧
      ∀ n f, MapCode E f → ¬ Projection E (sum n) q f := by
  have a := hv.adjoins hn dc
  obtain ⟨q,mq,hq,iq⟩ := (S.intermediate_idempotent h hc hs hg hn dc lo hi hv).2
  refine ⟨fun n pos => ⟨?_,a.selective.free_finiteSum a.zf a.added pos,
    hv.finiteSum_not_idempotent hn dc pos⟩,
    q,mq,hq,iq,fun n _ => hv.no_projection_finiteSum hn dc n hq iq⟩
  exact (((Rel.of_free a.added a.selective.1).generated_finiteSum a.zf n).uf a.zf).internal

end Idempotent_Ultrafilters.Universe.Site
