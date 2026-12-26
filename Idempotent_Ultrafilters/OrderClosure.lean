module

public import Idempotent_Ultrafilters.OrderAssembly
public import Idempotent_Ultrafilters.OrderUnion
public import Idempotent_Ultrafilters.OrderSiteExtend
public import Idempotent_Ultrafilters.RawClosedReals

/-! # Closure of forcing by well-ordered initial segments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace OrderSite

variable {A : V}

theorem closed (h : TransitiveZF M) (ha : A ∈ M) : (site h ha).Closed := by
  intro s hs hle
  let D := ZFSet.range (fun i => (s i).val)
  have hd : D ∈ M := Fusion.range_mem h hs
  have hv (L) (hl : L ∈ D) : Valid M A L := by
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hl
    exact (s i).valid
  obtain ⟨ho,he⟩ := valid_union h ha hd hv (chain_directed hle)
  refine ⟨P.mk _ ⟨h.unions _ hd,ho⟩,fun i => ?_⟩
  rw [P.le_iff,P.val_mk]
  exact he _ (ZFSet.mem_range.mpr ⟨i,rfl⟩)

theorem union_order (h : TransitiveZF M) (ha : A ∈ M)
    {G : Set (P M A)} (hg : (site h ha).GroundGeneric G)
    (hh : ∀ x ∈ A, ∃ p ∈ G, ZFSet.pair x x ∈ p.val) :
    ∃ L ∈ (site h ha).ext G, IndexOrder ((site h ha).ext G) A L := by
  have hn := (site h ha).generic_extension h hg
  have inc := (site h ha).includes h hg.1
  have hd : stages G ∈ (site h ha).ext G := (site h ha).generic_mem h hg.1
  have hv (L) (hl : L ∈ stages G) : Valid ((site h ha).ext G) A L := by
    obtain ⟨p,_,rfl⟩ := mem_stages.mp hl
    exact p.valid.upward h p.mem inc
  obtain ⟨⟨B,_,hb,ho,he⟩,_⟩ := valid_union hn (inc ha) hd hv (stages_directed hg.1)
  have eq : A = B := by
    apply ZFSet.ext
    intro x
    refine ⟨fun hx => ?_,fun hx => hb hx⟩
    obtain ⟨p,hp,hx'⟩ := hh x hx
    obtain ⟨y,hy,_,_,e⟩ := he _ (ZFSet.mem_sUnion.mpr ⟨_,mem_stages.mpr ⟨p,hp,rfl⟩,hx'⟩)
    exact (ZFSet.pair_inj.mp e).1.symm ▸ hy
  subst B
  exact ⟨_,hn.unions _ hd,ho⟩

theorem well_order (h : TransitiveZF M) (ha : A ∈ M)
    {G : Set (P M A)} (hg : (site h ha).GroundGeneric G) :
    ∃ L ∈ (site h ha).ext G, IndexOrder ((site h ha).ext G) A L := by
  apply union_order h ha hg
  intro x hx
  have hd := ((Term.param (n := 1) (ordered_mem h (h.transitive ha hx)
    (h.transitive ha hx))).mem (first M 0))
  obtain ⟨D,hD,hE⟩ := hd.separate h (site h ha).inside
  have eq (p : P M A) : (site h ha).code p ∈ D ↔ ZFSet.pair x x ∈ p.val :=
    (hE _).trans (and_iff_right ((site h ha).point p))
  obtain ⟨p,hp,he⟩ := hg.2 D hD (by
    intro p
    obtain ⟨q,hq,hh⟩ := extend h ha p hx
    exact ⟨q,(eq q).mpr hh,hq⟩)
  exact ⟨p,hp,(eq p).mp he⟩

end OrderSite

/-- A real-preserving choice extension, with no large cardinal hypothesis.
The well-ordered cover is used only to pass from an order of the reals
to choice for every set. -/
theorem choice_extension (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) :
    ∃ N : Set V, N.Countable ∧ TransitiveZF N ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧ OrdersReals N ∧ InternalChoice N := by
  let S := OrderSite.site h (reals_mem h)
  obtain ⟨p⟩ := OrderSite.nonempty h (family (reals M))
  obtain ⟨G,hg,_,hn,hN⟩ := S.generic_exists h hm p
  have he := S.no_reals h hc (OrderSite.closed h (reals_mem h)) hg
  have ho : OrdersReals (S.ext G) := by
    unfold OrdersReals
    rw [← he]
    exact OrderSite.well_order h (reals_mem h) hg
  exact ⟨_,hn,hN,S.includes h hg.1,he,S.ordinals h hg.1,ho,
    (S.preserve_cover h hg ht).choice hN (ho.realChoice hN)⟩

end Idempotent_Ultrafilters.Universe
