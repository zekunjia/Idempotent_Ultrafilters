module

public import Idempotent_Ultrafilters.OrderSite

/-! # Density of conditions containing a prescribed point -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

variable {M : Set V} {A L B a : V}

private theorem append_order (h : TransitiveZF M) (hb : B ∈ M) (ha : a ∈ M)
    (hl : L ∈ M) (ho : IndexOrder M B L)
    (hedge : ∀ z ∈ L, ∃ x ∈ B, ∃ y ∈ B, z = ZFSet.pair x y) (hn : a ∉ B) :
    ∃ K ∈ M, Ends K L ∧ ZFSet.pair a a ∈ K ∧ IndexOrder M (insert a B) K ∧
      ∀ z ∈ K, ∃ x ∈ insert a B, ∃ y ∈ insert a B, z = ZFSet.pair x y := by
  have old {x y} (e : ZFSet.pair x y ∈ L) : x ∈ B ∧ y ∈ B := by
    obtain ⟨u,hu,v,hv,eq⟩ := hedge _ e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨hu,hv⟩
  let D := insert a B
  have hd : D ∈ M := insert_mem h ha hb
  have had : a ∈ D := ZFSet.mem_insert _ _
  obtain ⟨T,ht,he⟩ := ((first M 0).pair (Term.param ha) h).image h hd
  let K := L ∪ T
  have hk : K ∈ M := by
    have hm := h.unions _ (h.pairing _ hl _ ht)
    rwa [ZFSet.sUnion_pair] at hm
  have edge (u v) : ZFSet.pair u v ∈ K ↔ ZFSet.pair u v ∈ L ∨ (u ∈ D ∧ v = a) := by
    rw [ZFSet.mem_union,he]
    apply or_congr_right
    constructor
    · rintro ⟨w,hw,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨hw,rfl⟩
    · rintro ⟨hu,rfl⟩
      exact ⟨_,hu,rfl⟩
  have top (u) (hu : u ∈ D) := (edge u a).mpr (Or.inr ⟨hu,rfl⟩)
  have sub : L ⊆ K := fun _ hz => ZFSet.mem_union.mpr (Or.inl hz)
  have back {u v} (hv : v ∈ B) (e : ZFSet.pair u v ∈ K) : ZFSet.pair u v ∈ L :=
    ((edge _ _).mp e).resolve_right fun w => hn (w.2 ▸ hv)
  refine ⟨K,hk,⟨sub,fun _ _ hy => back (old hy).2⟩,top _ had,⟨?_,?_,?_⟩,?_⟩
  · intro x _ y _ ex ey
    rcases (edge _ _).mp ex with ex' | ⟨_,rfl⟩
    · exact ho.antisymm _ (old ex').1 _ (old ex').2 ex' (back (old ex').1 ey)
    · rcases (edge _ _).mp ey with ey' | e
      · exact (hn (old ey').1).elim
      · exact e.2
  · intro x hx y _ z _ ex ey
    rcases (edge _ _).mp ey with ey' | ⟨_,rfl⟩
    · have ex' := back (old ey').1 ex
      exact sub (ho.trans _ (old ex').1 _ (old ey').1 _ (old ey').2 ex' ey')
    · exact top _ hx
  · intro C hc hs hne
    obtain ⟨E,hm,hE⟩ := ((first M 0).mem (Term.param hb)).separate h hc
    by_cases e : ∃ x, x ∈ E
    · obtain ⟨x,hx,hmin⟩ := ho.least E hm (fun z hz => ((hE z).mp hz).2) e
      have hxc := ((hE x).mp hx).1
      refine ⟨x,hxc,fun y hy => ?_⟩
      rcases ZFSet.mem_insert_iff.mp (hs hy) with rfl | hyb
      · exact top _ (hs hxc)
      · exact sub (hmin _ ((hE y).mpr ⟨hy,hyb⟩))
    · have all (y) (hy : y ∈ C) : y = a :=
        (ZFSet.mem_insert_iff.mp (hs hy)).resolve_right fun hyb => e ⟨y,(hE y).mpr ⟨hy,hyb⟩⟩
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,fun y hy => (edge _ _).mpr (Or.inr ⟨hs hx,all _ hy⟩)⟩
  · intro z hz
    rcases ZFSet.mem_union.mp hz with hz' | hz'
    · obtain ⟨u,hu,v,hv,rfl⟩ := hedge _ hz'
      exact ⟨_,ZFSet.mem_insert_of_mem a hu,_,ZFSet.mem_insert_of_mem a hv,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := (he _).mp hz'
      exact ⟨u,hu,a,had,rfl⟩

/-- If the point is missing, add it above every old point. -/
theorem extend (h : TransitiveZF M) (ha : A ∈ M) (p : P M A) (hx : a ∈ A) :
    ∃ q ≤ p, ZFSet.pair a a ∈ q.val := by
  obtain ⟨B,hb,hs,ho,he⟩ := p.valid
  by_cases e : a ∈ B
  · exact ⟨p,le_rfl,(ho.comparable h hb e e).elim id id⟩
  have hm := h.transitive ha hx
  obtain ⟨K,hk,hle,haa,ho',he'⟩ := append_order h hb hm p.mem ho he e
  have sub : insert a B ⊆ A := by
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzb
    · exact hx
    · exact hs hzb
  have hv : Valid M A K := ⟨_,insert_mem h hm hb,sub,ho',he'⟩
  refine ⟨P.mk K ⟨hk,hv⟩,?_,?_⟩
  · rwa [P.le_iff,P.val_mk]
  · rwa [P.val_mk]

end Idempotent_Ultrafilters.Universe.OrderSite
