module

public import Idempotent_Ultrafilters.OrderSiteBase

/-!
# Directed unions of internal well-orders under end extension

The field is recovered by separating on the diagonal of the union.
Antisymmetry and transitivity need only two edges at a time. For least
elements, choose one stage meeting the given set and minimize on that
stage; end extension rules out any later element preceding this minimum.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

variable {M : Set V} {A D : V}

private theorem endpoints {B L x y : V}
    (he : ∀ z ∈ L, ∃ u ∈ B, ∃ v ∈ B, z = ZFSet.pair u v)
    (e : ZFSet.pair x y ∈ L) : x ∈ B ∧ y ∈ B := by
  obtain ⟨u,hu,v,hv,h⟩ := he _ e
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp h
  exact ⟨hu,hv⟩

private theorem diagonal {B L x : V} (h : TransitiveZF M) (hb : B ∈ M)
    (ho : IndexOrder M B L) (hx : x ∈ B) : ZFSet.pair x x ∈ L :=
  (ho.comparable h hb hx hx).elim id id

private theorem stage_of_two
    (hdir : ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K)
    {x y : V} (hx : x ∈ ZFSet.sUnion D) (hy : y ∈ ZFSet.sUnion D) :
    ∃ T ∈ D, x ∈ T ∧ y ∈ T := by
  obtain ⟨L,hL,hx'⟩ := ZFSet.mem_sUnion.mp hx
  obtain ⟨K,hK,hy'⟩ := ZFSet.mem_sUnion.mp hy
  obtain ⟨T,hT,e,f⟩ := hdir L hL K hK
  exact ⟨T,hT,e.1 hx',f.1 hy'⟩

theorem union_ends
    (hdir : ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K) :
    ∀ L ∈ D, Ends (ZFSet.sUnion D) L := by
  intro L hL
  refine ⟨fun _ e => ZFSet.mem_sUnion.mpr ⟨L,hL,e⟩,?_⟩
  intro x y hy he
  obtain ⟨K,hK,hxy⟩ := ZFSet.mem_sUnion.mp he
  obtain ⟨_,_,a,b⟩ := hdir L hL K hK
  exact a.2 x y hy (b.1 hxy)

private theorem union_least (h : TransitiveZF M)
    (hv : ∀ L ∈ D, Valid M A L)
    (hdir : ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K)
    {X : V} (hx : X ∈ M) (hdiag : ∀ u ∈ X, ZFSet.pair u u ∈ ZFSet.sUnion D)
    (hne : ∃ u, u ∈ X) : ∃ m ∈ X, ∀ v ∈ X, ZFSet.pair m v ∈ ZFSet.sUnion D := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨L,hL,hu'⟩ := ZFSet.mem_sUnion.mp (hdiag u hu)
  obtain ⟨B,hB,_,ho,he⟩ := hv L hL
  obtain ⟨Y,hY,hsub⟩ := ((first M 0).mem (Term.param hB)).separate h hx
  obtain ⟨m,hm,hmin⟩ := ho.least Y hY (fun _ e => ((hsub _).mp e).2)
    ⟨u,(hsub _).mpr ⟨hu,(endpoints he hu').1⟩⟩
  obtain ⟨hmx,hmb⟩ := (hsub m).mp hm
  have hl := union_ends hdir L hL
  have hm' := diagonal h hB ho hmb
  refine ⟨m,hmx,fun v hv' => ?_⟩
  obtain ⟨T,hT,hmt,hvt⟩ := stage_of_two hdir (hl.1 hm') (hdiag v hv')
  obtain ⟨U,hU,_,hto,het⟩ := hv T hT
  rcases hto.comparable h hU (endpoints het hmt).1 (endpoints het hvt).1 with e | e
  · exact ZFSet.mem_sUnion.mpr ⟨T,hT,e⟩
  · have hvL := hl.2 v m hm' (ZFSet.mem_sUnion.mpr ⟨T,hT,e⟩)
    exact hl.1 (hmin v ((hsub v).mpr ⟨hv',(endpoints he hvL).1⟩))

/-- An internal directed set of end extensions has its union as a common
end extension. No nonemptiness or chain-length assumption is needed. -/
theorem valid_union (h : TransitiveZF M) {A D : V} (ha : A ∈ M) (hd : D ∈ M)
    (hv : ∀ L ∈ D, Valid M A L)
    (hdir : ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K) :
    Valid M A (ZFSet.sUnion D) ∧ ∀ L ∈ D, Ends (ZFSet.sUnion D) L := by
  have test := (Term.param (h.unions D hd)).relation (first M 0) (first M 0) h
  obtain ⟨B,hB,he⟩ := test.separate h ha
  refine ⟨⟨B,hB,fun _ e => ((he _).mp e).1,⟨?_,?_,?_⟩,?_⟩,union_ends hdir⟩
  · intro x _ y _ e f
    obtain ⟨L,hL,hxy,hyx⟩ := stage_of_two hdir e f
    obtain ⟨_,_,_,ho,hend⟩ := hv L hL
    obtain ⟨hx,hy⟩ := endpoints hend hxy
    exact ho.antisymm x hx y hy hxy hyx
  · intro x _ y _ z _ e f
    obtain ⟨L,hL,hxy,hyz⟩ := stage_of_two hdir e f
    obtain ⟨_,_,_,ho,hend⟩ := hv L hL
    obtain ⟨hx,hy⟩ := endpoints hend hxy
    exact ZFSet.mem_sUnion.mpr ⟨L,hL,ho.trans x hx y hy z (endpoints hend hyz).2 hxy hyz⟩
  · intro X hX hsub hne
    exact union_least h hv hdir hX (fun u hu => ((he u).mp (hsub hu)).2) hne
  · intro z hz
    obtain ⟨L,hL,hz'⟩ := ZFSet.mem_sUnion.mp hz
    obtain ⟨W,hW,hsub,ho,hend⟩ := hv L hL
    have inc : W ⊆ B := fun u hu => (he u).mpr
      ⟨hsub hu,ZFSet.mem_sUnion.mpr ⟨L,hL,diagonal h hW ho hu⟩⟩
    obtain ⟨x,hx,y,hy,e⟩ := hend z hz'
    exact ⟨x,inc hx,y,inc hy,e⟩

end Idempotent_Ultrafilters.Universe.OrderSite
