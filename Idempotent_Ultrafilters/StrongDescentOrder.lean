module

public import Idempotent_Ultrafilters.StrongSize

/-!
# Small internally well-ordered sets remain small in an inner model

For a well-order belonging to the inner model, gather all its possible
ordinal labels below the prescribed height. The least labels form a
partial function before totality is known. Bounding this one function
in the ambient model leaves room to label a putative first missing point.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {N : Set V} {K W L : V}

namespace IndexOrder

private theorem matrix (h : TransitiveZF N) {X Y : V} (mx : X ∈ N) (my : Y ∈ N)
    {R : V → V → Prop} (d : Definable N (fun v : Env 2 => R (v 0) (v 1))) :
    ∃ A ∈ N, ∀ x y, ZFSet.pair x y ∈ A ↔ x ∈ X ∧ y ∈ Y ∧ R x y := by
  obtain ⟨A,ma,e⟩ := relation_set h mx my d
  refine ⟨A,ma,fun x y => ⟨?_,fun p => (e _).mpr ⟨x,p.1,y,p.2.1,p.2.2,rfl⟩⟩⟩
  intro ha
  obtain ⟨u,hu,v,hv,r,eq⟩ := (e _).mp ha
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
  exact ⟨hu,hv,r⟩

private theorem labels (h : TransitiveZF N) (mw : W ∈ N) (ml : L ∈ N)
    (mk : K ∈ N) (ok : K.IsOrdinal) :
    ∃ U ∈ N, Certificate N W L U ∧
      ∀ x ∈ W, ∀ i ∈ K, (∀ u ∈ W, Earlier L u x → ∃ j ∈ i, ZFSet.pair u j ∈ U) →
        ZFSet.pair x i ∈ U := by
  let R (x i : V) := ∃ C ∈ N, Certificate N W L C ∧ ZFSet.pair x i ∈ C
  have d : Definable N (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Hierarchy.exValue
    have t := first N 2
    exact (certificate_def h mw ml t).and
      (t.relation (first N 1).weaken (first N 0).weaken.weaken h)
  obtain ⟨U,mu,e⟩ := matrix h mw mk (R := R) d
  have cert : Certificate N W L U := by
    intro x hx i mi hi u hu earlier
    obtain ⟨_,ik,C,mc,c,xc⟩ := (e x i).mp hi
    obtain ⟨j,ji,uj⟩ := c x hx i mi xc u hu earlier
    exact ⟨j,ji,(e u j).mpr ⟨hu,ok.mem_trans ji ik,C,mc,c,uj⟩⟩
  refine ⟨U,mu,cert,fun x hx i hi prev => (e x i).mpr
    ⟨hx,hi,insert (ZFSet.pair x i) U,?_,?_,?_⟩⟩
  · exact insert_mem h (ordered_mem h (h.transitive mw hx) (h.transitive mk hi)) mu
  · intro a ha b mb ab u hu p
    rcases ZFSet.mem_insert_iff.mp ab with eq | mem
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      obtain ⟨j,hj,hp⟩ := prev u hu p
      exact ⟨j,hj,ZFSet.mem_insert_of_mem _ hp⟩
    · obtain ⟨j,hj,hp⟩ := cert a ha b mb mem u hu p
      exact ⟨j,hj,ZFSet.mem_insert_of_mem _ hp⟩
  · exact ZFSet.mem_insert _ _

/-- If partial ordinal-valued maps on the well-order are bounded below
the height, an ordinal strictly below that height covers the whole order. -/
theorem small_of_bounded (ho : IndexOrder N W L) (h : TransitiveZF N)
    (mw : W ∈ N) (ml : L ∈ N) (mk : K ∈ N) (ok : K.IsOrdinal)
    (bound : ∀ f ∈ N, Functional f →
      ∃ b ∈ K, ∀ x ∈ W, ∀ i ∈ K, ZFSet.pair x i ∈ f → i ∈ b) : BelowSize N K W := by
  obtain ⟨U,mu,cert,extend⟩ := labels h mw ml mk ok
  let P (x i : V) := ZFSet.pair x i ∈ U ∧ ∀ j ∈ i, ZFSet.pair x j ∉ U
  have d {n : ℕ} {x i : Env n → V} (a : Term N x) (b : Term N i) :
      Definable N (fun v => P (x v) (i v)) := by
    unfold P
    apply ((Term.param mu).relation a b h).and
    apply Tower.ball h b
    exact ((Term.param mu).relation a.weaken (first N n) h).neg
  obtain ⟨F,mf,ef⟩ := matrix h mw mk (R := P) (d (first N 1) (first N 0).weaken)
  have fn : Functional F := by
    intro x i j xi xj
    obtain ⟨_,hi,pi⟩ := (ef _ _).mp xi
    obtain ⟨_,hj,pj⟩ := (ef _ _).mp xj
    rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with e | e | e
    · exact (pj.2 i e pi.1).elim
    · exact e
    · exact (pi.2 j e pj.1).elim
  obtain ⟨b,hb,small⟩ := bound F mf fn
  have total (x : V) (hx : x ∈ W) : ∃ i ∈ K, P x i := by
    by_contra fail
    let B := ZFSet.sep (fun y => ¬ ∃ i ∈ K, P y i) W
    have bs : B ⊆ W := fun _ e => (ZFSet.mem_sep.mp e).1
    obtain ⟨z,hz,minz⟩ := ho.external_least h mw ml bs ⟨x,ZFSet.mem_sep.mpr ⟨hx,fail⟩⟩
    have zb : ZFSet.pair z b ∈ U := by
      apply extend z (bs hz) b hb
      intro y hy before
      have someLabel : ∃ i ∈ K, P y i := by
        by_contra bad
        have zy := minz y (ZFSet.mem_sep.mpr ⟨hy,bad⟩)
        exact before.2 (ho.antisymm _ hy _ (bs hz) before.1 zy)
      obtain ⟨i,hi,pi⟩ := someLabel
      exact ⟨i,small y hy i hi ((ef y i).mpr ⟨hy,hi,pi⟩),pi.1⟩
    obtain ⟨i,⟨hi,zi⟩,mn⟩ := ZFSet.mem_wf.has_min
      {j : V | j ∈ K ∧ ZFSet.pair z j ∈ U} ⟨b,hb,zb⟩
    exact (ZFSet.mem_sep.mp hz).2
      ⟨i,hi,zi,fun j ji zj => mn j ⟨ok.mem_trans ji hi,zj⟩ ji⟩
  obtain ⟨G,mg,eg⟩ := matrix h mk mw (R := fun i x => P x i)
    (d (first N 0).weaken (first N 1))
  refine ⟨b,hb,G,mg,?_,?_⟩
  · intro i x y ix iy
    obtain ⟨hi,hx,px⟩ := (eg _ _).mp ix
    obtain ⟨_,hy,py⟩ := (eg _ _).mp iy
    have mi := h.transitive mk hi
    by_contra ne
    rcases ho.comparable h mw hx hy with xy | yx
    · obtain ⟨j,ji,xj⟩ := cert y hy i mi py.1 x hx ⟨xy,ne⟩
      exact px.2 j ji xj
    · obtain ⟨j,ji,yj⟩ := cert x hx i mi px.1 y hy ⟨yx,Ne.symm ne⟩
      exact py.2 j ji yj
  · intro x hx
    obtain ⟨i,hi,pi⟩ := total x hx
    exact ⟨i,small x hx i hi ((ef x i).mpr ⟨hx,hi,pi⟩),(eg i x).mpr ⟨hi,hx,pi⟩⟩

end IndexOrder

end Idempotent_Ultrafilters.Universe
