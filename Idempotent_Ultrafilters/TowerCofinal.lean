module

public import Idempotent_Ultrafilters.TowerRequest
public import Idempotent_Ultrafilters.TowerDiagonal

/-! # Cofinal requests at successor and limit stages -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

noncomputable section


variable {E F a b c d l : V}

structure Rows (F : V) : Prop where
  ordinal : ∀ a ∈ F, (ht a).IsOrdinal
  rigid : ∀ a ∈ F, ∀ b ∈ F, ht a = ht b → a = b
  functional : ∀ a ∈ F, Functional (enumeration a)
  covers : ∀ a ∈ F, ∀ j ∈ ht a, ∃ n : ℕ, ZFSet.pair (nat n) j ∈ enumeration a

theorem Above.unique (t : Rows F) (ma : a ∈ F) (mb : b ∈ F)
    (ha : Above F c a) (hb : Above F c b) : a = b := by
  rcases (t.ordinal _ ma).mem_trichotomous (t.ordinal _ mb) with e | e | e
  · exact (hb.2 _ ma e ha.1).elim
  · exact t.rigid _ ma _ mb e
  · exact (ha.2 _ mb e hb.1).elim

theorem exists_above (e : Ceiling F c) (t : d ∈ c) :
    ∃ a ∈ F, Above F d a := by
  obtain ⟨a,ma,da⟩ := e.2 d t
  suffices ∀ u : V, ∀ a ∈ F, ht a = u → d ∈ u → ∃ b ∈ F, Above F d b from
    this _ _ ma rfl da
  intro u
  induction u using ZFSet.inductionOn with
  | h u ih =>
    intro x mx ex dx
    by_cases r : ∃ y ∈ F, ht y ∈ u ∧ d ∈ ht y
    · obtain ⟨y,my,le,dy⟩ := r
      exact ih _ le y my rfl dy
    · subst u
      exact ⟨x,mx,dx,fun y my le dy => r ⟨y,my,le,dy⟩⟩

theorem Ceiling.not_highest (e : Ceiling F c) (t : Rows F) (ma : a ∈ F) :
    ¬ Highest F a := by
  intro g
  obtain ⟨b,mb,ab⟩ := e.2 _ (e.1 _ ma)
  rcases g b mb with eq|ba
  · rw [eq] at ab
    exact ZFSet.mem_irrefl _ ab
  · exact ZFSet.mem_irrefl _ ((t.ordinal _ ma).mem_trans ab ba)

theorem Ceiling.unique (e : Ceiling F c) (s : Ceiling F d) (oc : c.IsOrdinal)
    (od : d.IsOrdinal) : c = d := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,mb,hb⟩ := e.2 x hx
    exact od.mem_trans hb (s.1 _ mb)
  · intro hx
    obtain ⟨b,mb,hb⟩ := s.2 x hx
    exact oc.mem_trans hb (e.1 _ mb)

def Proper (E : V) :=
  Functional E ∧ ∀ w ∈ E, ∃ c : V, c.IsOrdinal ∧ ∃ d l, w = ZFSet.pair c (ZFSet.pair d l)

/-- The history has a last row, or its heights approach a point with a ladder.
The first alternative also accommodates the empty history. -/
def Ready (E F : V) :=
  (∀ a ∈ F, ∃ b ∈ F, Highest F b) ∨ ∃ c : V, c.IsOrdinal ∧ Ceiling F c ∧ LadderAt E c

theorem Highest.unique (t : Rows F) (ma : a ∈ F) (mb : b ∈ F)
    (ha : Highest F a) (hb : Highest F b) : a = b := by
  apply t.rigid _ ma _ mb
  rcases hb _ ma with e | ab
  · exact e
  rcases ha _ mb with e | ba
  · exact e.symm
  exact (ZFSet.mem_irrefl _ ((t.ordinal _ mb).mem_trans ba ab)).elim

theorem Request.normalize (t : Rows F) (pr : Proper E) (ma : a ∈ F) (hc : c.IsOrdinal)
    (top : Ceiling F c) (lad : ZFSet.pair c (ZFSet.pair d l) ∈ E)
    {n : ℕ} (r : Request E F n a) :
    ∃ x ∈ F, Above F d x ∧ ∃ j ∈ d, ZFSet.pair (nat n) j ∈ enumeration x ∧
      ∃ u ∈ c, ZFSet.pair j u ∈ l ∧ Above F u a := by
  rcases r with hi | ⟨w,mw,e,step⟩
  · exact (top.not_highest t ma hi).elim
  obtain ⟨c',oc,d',l',rfl⟩ := pr.2 _ mw
  simp only [leftPart_pair,rightPart_pair] at step e
  obtain rfl := top.unique e hc oc
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp (pr.1 lad mw)
  exact step

theorem Request.unique (t : Rows F) (pr : Proper E) (ready : Ready E F)
    (ma : a ∈ F) (mb : b ∈ F) {n : ℕ}
    (r : Request E F n a) (s : Request E F n b) : a = b := by
  rcases ready with last | ⟨c,hc,top,d,_,l,lad,fn,_⟩
  · obtain ⟨x,mx,hx⟩ := last _ ma
    have high {y} (p : Request E F n y) : Highest F y := by
      rcases p with hy|⟨_,_,e,_⟩
      · exact hy
      exact (e.not_highest t mx hx).elim
    exact Highest.unique t ma mb (high r) (high s)
  obtain ⟨x,mx,ax,j,_,jx,u,_,ju,ua⟩ := r.normalize t pr ma hc top lad
  obtain ⟨y,my,ay,i,_,iy,v,_,iv,vb⟩ := s.normalize t pr mb hc top lad
  obtain rfl := Above.unique t mx my ax ay
  obtain rfl := t.functional _ mx jx iy
  obtain rfl := fn ju iv
  exact Above.unique t ma mb ua vb

theorem requested (t : Rows F) (ready : Ready E F) (ma : a ∈ F) :
    ∃ n : ℕ, ∃ b ∈ F, Request E F n b ∧ (ht a = ht b ∨ ht a ∈ ht b) := by
  rcases ready with last | ⟨c,_,top,d,dc,l,lad,_,cof⟩
  · obtain ⟨b,mb,hb⟩ := last _ ma
    exact ⟨0,b,mb,.inl hb,hb _ ma⟩
  obtain ⟨x,mx,ax⟩ := exists_above top dc
  obtain ⟨j,jd,u,uc,ju,au⟩ := cof _ (top.1 _ ma)
  obtain ⟨n,gj⟩ := t.covers _ mx _ ((t.ordinal _ mx).mem_trans jd ax.1)
  obtain ⟨b,mb,ab⟩ := exists_above top uc
  refine ⟨n,b,mb,.inr ⟨_,lad,?_⟩,.inr ((t.ordinal _ mb).mem_trans au ab.1)⟩
  simp only [leftPart_pair,rightPart_pair]
  exact ⟨top,x,mx,ax,j,jd,gj,u,uc,ju,ab⟩

end

end Idempotent_Ultrafilters.Universe.Tower
