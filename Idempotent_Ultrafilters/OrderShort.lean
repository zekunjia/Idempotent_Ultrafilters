module

public import Idempotent_Ultrafilters.OrderCountExtend
public import Idempotent_Ultrafilters.OrderCountClosed
public import Idempotent_Ultrafilters.OrderInitial
public import Idempotent_Ultrafilters.RawAdjoin

/-! # Adjoining a well-order with countable initial segments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace OrderSite

variable {A : V}

theorem short_order (h : TransitiveZF M) (ha : A ∈ M)
    {G : Set (Q M A)} (hg : (countSite h ha).GroundGeneric G) :
    ∃ L ∈ (countSite h ha).ext G, ShortOrder ((countSite h ha).ext G) A L := by
  apply short_generic h ha _ (fun _ => rfl) hg
  intro x hx
  have hd := ((Term.param (n := 1) (ordered_mem h (h.transitive ha hx)
    (h.transitive ha hx))).mem (first M 0))
  obtain ⟨D,hD,hE⟩ := hd.separate h (countSite h ha).inside
  have eq (p : Q M A) : (countSite h ha).code p ∈ D ↔ ZFSet.pair x x ∈ p.val.val :=
    (hE _).trans (and_iff_right ((countSite h ha).point p))
  obtain ⟨p,hp,he⟩ := hg.2 D hD (by
    intro p
    obtain ⟨q,hq,hh⟩ := extendQ h ha p hx
    exact ⟨q,(eq q).mpr hh,hq⟩)
  exact ⟨p,hp,(eq p).mp he⟩

end OrderSite

theorem short_extension (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) :
    ∃ N : Set V, N.Countable ∧ TransitiveZF N ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧ ShortReals N ∧ InternalChoice N := by
  let S := OrderSite.countSite h (reals_mem h)
  obtain ⟨p⟩ := OrderSite.nonemptyQ h (family (reals M))
  obtain ⟨G,hg,_,hn,hN⟩ := S.generic_exists h hm p
  have he := S.no_reals h hc (OrderSite.closedQ h hc (reals_mem h)) hg
  have ho : ShortReals (S.ext G) := by
    unfold ShortReals
    rw [← he]
    exact OrderSite.short_order h (reals_mem h) hg
  exact ⟨_,hn,hN,S.includes h hg.1,he,S.ordinals h hg.1,ho,
    (S.preserve_cover h hg ht).choice hN (ho.orders.realChoice hN)⟩

end Idempotent_Ultrafilters.Universe
