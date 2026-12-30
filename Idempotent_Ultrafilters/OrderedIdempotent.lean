module

public import Idempotent_Ultrafilters.FixedCover
public import Idempotent_Ultrafilters.LeastRealModel
public import Idempotent_Ultrafilters.UniverseEllis

/-! # Free idempotents from a well-order of the reals

Take the hereditary hull with a single parameter encoding both a family
of reals and an order. Only the restriction of the order to pairs of
reals needs to belong to this inner model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {b L : V} {u : Mixed.Family}

namespace Fixed

theorem components (h : TransitiveZF M) {a c : V} (ma : a ∈ M) (mc : c ∈ M) :
    a ∈ hullOf M (params M (ZFSet.pair a c)) ∧ c ∈ hullOf M (params M (ZFSet.pair a c)) := by
  let T := top M (params M (ZFSet.pair a c))
  have p := Expr.param (n := 2) (S := params M (ZFSet.pair a c))
    ⟨ordered_mem h ma mc,mem_insert _ _⟩
  refine ⟨⟨ma,?_⟩,⟨mc,?_⟩⟩
  · apply (((T 0).weaken.pair (T 1) h).eq p).ex.congr
    intro v _
    simp only [drop_cons,Fin.cons_zero,ZFSet.pair_inj]
    exact ⟨fun ⟨_,_,e,_⟩ => e,fun e => ⟨_,mc,e,rfl⟩⟩
  · apply (((T 1).pair (T 0).weaken h).eq p).ex.congr
    intro v _
    simp only [drop_cons,Fin.cons_zero,ZFSet.pair_inj]
    exact ⟨fun ⟨_,_,_,e⟩ => e,fun e => ⟨_,ma,rfl,e⟩⟩

theorem realModel (h : TransitiveZF M) (mb : b ∈ M) : RealModel M (model M b) :=
  ⟨zf h mb,sub M b,same h b,fun _ o => ⟨fun e => sub M b e,
    fun e => expands M b ((realInner.same_ordinals h o).mpr e)⟩⟩

theorem ordered (h : TransitiveZF M) (mb : b ∈ M) (hl : L ∈ hullOf M (params M b))
    (order : IndexOrder M (family (reals M)) L) : OrdersReals (model M b) := by
  have hn := zf h mb
  have mr : family (reals M) ∈ model M b := by rw [← same h b]; exact reals_mem hn
  let R := family (reals M)
  let T := top M (params M b)
  obtain ⟨J,mj,e⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun x y => ZFSet.pair x y ∈ L)
    (((first M 1).pair (first M 0).weaken h).mem (Term.param hl.1))
  have nj : J ∈ model M b := by
    apply (visible h mb).by_mem h mj
    · have t : Named M (params M b) (fun v : Env 1 =>
          ∃ a ∈ R, ∃ c ∈ R, ZFSet.pair a c ∈ L ∧ ZFSet.pair a c = v 0) := by
        apply (hull_expr (inner_hull mr)).someIn h
        apply (hull_expr (inner_hull mr)).someIn h
        have p := (T 1).weaken.pair (T 2) h
        exact (p.mem (hull_expr hl)).and (p.eq (T 0).weaken.weaken)
      exact t.congr fun _ _ => (e _).symm
    · intro z hz
      obtain ⟨a,ha,c,hc,_,rfl⟩ := (e _).mp hz
      exact ordered_mem hn (hn.transitive mr ha) (hn.transitive mr hc)
  have eq {x y : V} (hx : x ∈ R) (hy : y ∈ R) :
      ZFSet.pair x y ∈ J ↔ ZFSet.pair x y ∈ L :=
    ⟨fun a => by obtain ⟨_,_,_,_,v,eq⟩ := (e _).mp a; exact eq ▸ v,
      fun a => (e _).mpr ⟨_,hx,_,hy,a,rfl⟩⟩
  unfold OrdersReals
  rw [same h b]
  refine ⟨J,nj,fun x hx y hy e f =>
    order.antisymm x hx y hy ((eq hx hy).mp e) ((eq hy hx).mp f),
    fun x hx y hy z hz e f => (eq hx hz).mpr
      (order.trans x hx y hy z hz ((eq hx hy).mp e) ((eq hy hz).mp f)),?_⟩
  intro A mA le ne
  obtain ⟨x,hx,t⟩ := order.least _ (sub M b mA) le ne
  exact ⟨x,hx,fun y hy => (eq (le hx) (le hy)).mpr (t y hy)⟩

end Fixed

/-- The smaller choice model can retain any one prescribed family of reals. -/
theorem OrdersReals.choice_submodel (ho : OrdersReals M) (h : TransitiveZF M)
    (mu : family u ∈ M) : ∃ N, RealModel M N ∧ family u ∈ N ∧ InternalChoice N := by
  obtain ⟨L,ml,well⟩ := ho
  let b := ZFSet.pair (family u) L
  have mb : b ∈ M := ordered_mem h mu ml
  obtain ⟨hu,hl⟩ := Fixed.components h mu ml
  have n := Fixed.realModel h mb
  refine ⟨_,n,(Fixed.visible h mb).close h hu ?_,
    (Fixed.cover h mb).choice n.zf ((Fixed.ordered h mb hl well).realChoice n.zf)⟩
  intro x hx
  obtain ⟨X,hX,rfl⟩ := mem_family_iff.mp hx
  exact show X ∈ reals (Fixed.model M b) by rw [n.same]; exact domain h mu hX

/-- No choice axiom in the ambient model is required. -/
theorem OrdersReals.idempotent (ho : OrdersReals M) (h : TransitiveZF M) :
    HasIdempotent M := by
  obtain ⟨N,n,_,ac⟩ := ho.choice_submodel h (reals_mem h)
  obtain ⟨q,mq,f,i⟩ := ac.idempotent n.zf
  exact ⟨q,n.sub mq,n.same ▸ f,n.same ▸ i⟩

end Idempotent_Ultrafilters.Universe
