module

public import Idempotent_Ultrafilters.OrdinalSeed

/-! # Assigning a single ordinal to each pure seed

A certificate need rank only the segment below its endpoint.
Use the index of the first layer containing any certified value;
a smaller seed then already has a value in a strictly earlier layer.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrdinalSeed

open ForcingName Hierarchy

variable {M S : Set V} {x y a Y : V} {k : ℕ} {p q r : Env k → V}

def Valid (M : Set V) (e C : V) : Prop :=
  ∀ x ∈ M, Before M x e → ∀ y ∈ M, ZFSet.pair x y ∈ C →
    ∀ u ∈ M, Before M u x → u ≠ x → ∃ v ∈ y, ZFSet.pair u v ∈ C

def Reached (M : Set V) (x Y : V) : Prop :=
  ∃ C ∈ M, Valid M x C ∧ ∃ y ∈ Y, ZFSet.pair x y ∈ C

def Label (M : Set V) (a x : V) : Prop :=
  PureSeed x ∧ ∃ Y ∈ M, Least M (Reached M) x Y ∧ layerIndex Y = a

theorem valid_named (h : TransitiveZF M) (hp : Expr M S p) (hq : Expr M S q) :
    Named M S fun v => Valid M (p v) (q v) := by
  unfold Valid
  apply Named.allValue
  have x := top M S k
  apply (before_named h x hp.weaken).imp
  apply Named.allValue
  have y := top M S (k+1)
  apply ((x.weaken.pair y h).mem hq.weaken.weaken).imp
  apply Named.allValue
  have u := top M S (k+2)
  apply (before_named h u x.weaken.weaken).imp
  apply (u.eq x.weaken.weaken).neg.imp
  apply y.weaken.someIn h
  exact (u.weaken.pair (top M S (k+3)) h).mem hq.weaken.weaken.weaken.weaken

theorem good_named (h : TransitiveZF M) (hp : Expr M S p) (hq : Expr M S q) :
    Named M S fun v => Good M (Reached M) (p v) (q v) := by
  apply (layer_test hq).and
  unfold Reached
  apply Named.someValue
  apply (valid_named h hp.weaken (top M S k)).and
  apply hq.weaken.someIn h
  exact (hp.weaken.weaken.pair (top M S (k+1)) h).mem (top M S k).weaken

theorem label_named (h : TransitiveZF M) (ha : Expr M S r) (hp : Expr M S p) :
    Named M S fun v => Label M (r v) (p v) := by
  unfold Label
  apply (pure_named h hp).and
  apply Named.someValue
  have Y := top M S k
  refine Named.and ?_ ((layerIndex_named h Y).eq ha.weaken)
  apply (good_named h hp.weaken Y).and
  apply Named.allValue
  exact ((top M S (k+1)).mem Y.weaken).imp
    (good_named h hp.weaken.weaken (top M S (k+1))).neg

theorem exists_label (h : TransitiveZF M) (mx : x ∈ M) (px : PureSeed x) :
    ∃ a ∈ M, a.IsOrdinal ∧ Label M a x := by
  obtain ⟨X,f,xX⟩ := bounded h mx
  obtain ⟨W,mw,L,ml,ord,hw,hl⟩ := restrict h f
  obtain ⟨C,mc,cert,y,my,b⟩ := ord.ranked h mw ml ((hw x).mpr ⟨xX,px⟩)
  have valid : Valid M x C := by
    intro v _ vx t mt vt u _ uv ne
    have vw := (hw v).mpr ⟨vx.2.2.1 X (f.mem h) f xX,vx.1⟩
    have uw := (hw u).mpr ⟨(uv.trans vx).2.2.1 X (f.mem h) f xX,uv.1⟩
    exact cert v vw t mt vt u uw ⟨(hl u uw v vw).mpr uv,ne⟩
  obtain ⟨Z,hz,yz⟩ := bounded h my
  obtain ⟨Y,g⟩ := exists_least (M := M) (P := Reached M) (x := x) (X := Z)
    ⟨hz,C,mc,valid,y,yz,b⟩
  exact ⟨_,layerIndex_mem h (g.1.1.mem h),g.1.1.index_ordinal h,px,Y,g.1.1.mem h,g,rfl⟩

private theorem earlier (h : TransitiveZF M) (mx : x ∈ M) (my : y ∈ M)
    (xy : Before M x y) (lx : Least M (Reached M) x Y)
    (ly : Least M (Reached M) y Y) : x = y := by
  by_contra ne
  obtain ⟨hy,C,mc,c,z,zy,yz⟩ := ly.1
  have yy : Before M y y := ⟨xy.2.1,xy.2.1,fun _ _ _ e => e,fun _ => .refl xy.2.1⟩
  obtain ⟨v,vz,xv⟩ := c y my yy z (h.transitive (hy.mem h) zy) yz x mx xy ne
  obtain ⟨T,ty,ht,vt⟩ := hy.predecessor h (ZFSet.mem_sUnion.mpr ⟨z,zy,vz⟩)
  exact lx.2 T (ht.mem h) ty
    ⟨ht,C,mc,(fun u mu ux => c u mu (ux.trans xy)),v,vt,xv⟩

theorem Label.unique (h : TransitiveZF M) (mx : x ∈ M) (my : y ∈ M)
    (lx : Label M a x) (ly : Label M a y) : x = y := by
  obtain ⟨px,U,_,u,rfl⟩ := lx
  obtain ⟨py,W,_,w,e⟩ := ly
  obtain rfl := w.1.1.index_injective u.1.1 h e
  rcases total h mx my px py with d|d
  · exact earlier h mx my d u w
  · exact (earlier h my mx d w u).symm

end Idempotent_Ultrafilters.Universe.OrdinalSeed
