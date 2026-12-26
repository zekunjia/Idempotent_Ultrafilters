module

public import Idempotent_Ultrafilters.PureSeed

/-!
# End-extending well-orders by one pairing operation

The diagonal of a relation specifies its current domain. At each successor
stage we retain the entire old order and put the previously absent pairs of
old elements at the end, in lexicographic order. In particular this procedure
does not require that the pair constructor be disjoint from the initial atoms.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SeedOrder

open Set

abbrev Rel := V → V → Prop

structure Ordered (T : V) (R : Rel) : Prop where
  inside : ∀ {x y}, R x y → x ∈ T ∧ y ∈ T
  diag : ∀ {x y}, R x y → R x x ∧ R y y
  antisymm : ∀ {x y}, R x y → R y x → x = y
  trans : ∀ {x y z}, R x y → R y z → R x z
  least : ∀ A : Set V, (∀ x ∈ A, R x x) → A.Nonempty → ∃ x ∈ A, ∀ y ∈ A, R x y

variable {T x y z : V} {R : Rel}

def Initial (T : V) (x y : V) :=
  x ∈ T ∧ y ∈ T ∧ x.IsOrdinal ∧ y.IsOrdinal ∧ (x = y ∨ x ∈ y)

theorem initial (T : V) : Ordered T (Initial T) := by
  constructor
  · exact fun e => ⟨e.1,e.2.1⟩
  · rintro x y ⟨hx,hy,ho,hp,_⟩
    exact ⟨⟨hx,hx,ho,ho,Or.inl rfl⟩,⟨hy,hy,hp,hp,Or.inl rfl⟩⟩
  · rintro x y ⟨_,_,_,_,e|e⟩ ⟨_,_,_,_,d⟩
    · exact e
    · exact (d.resolve_right (ZFSet.mem_asymm e)).symm
  · rintro x y z ⟨hx,_,ho,_,e⟩ ⟨_,hz,_,hp,d⟩
    refine ⟨hx,hz,ho,hp,?_⟩
    rcases e with rfl|e
    · exact d
    rcases d with rfl|d
    · exact Or.inr e
    exact Or.inr (hp.mem_trans e d)
  · intro A ha he
    obtain ⟨x,hx,hmin⟩ := ZFSet.mem_wf.has_min A he
    obtain ⟨hx',_,ho,_,_⟩ := ha x hx
    refine ⟨x,hx,fun y hy => ?_⟩
    obtain ⟨hy',_,hp,_,_⟩ := ha y hy
    exact ⟨hx',hy',ho,hp,ho.eq_or_mem_of_subset hp
      ((hp.notMem_iff_subset ho).mp (hmin y hy))⟩

def Fresh (T : V) (R : Rel) (x : V) :=
  x ∈ T ∧ ¬ R x x ∧ ∃ a ∈ T, ∃ b ∈ T, x = ZFSet.pair a b ∧ R a a ∧ R b b

def Lex (T : V) (R : Rel) (x y : V) :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, x = ZFSet.pair a b ∧ y = ZFSet.pair c d ∧
    R a c ∧ (a = c → R b d)

def Next (T : V) (R : Rel) (x y : V) :=
  R x y ∨ Fresh T R y ∧ (R x x ∨ Fresh T R x ∧ Lex T R x y)

theorem Fresh.lex (hx : Fresh T R x) : Lex T R x x := by
  obtain ⟨_,_,a,ha,b,hb,eq,u,v⟩ := hx
  exact ⟨a,ha,b,hb,a,ha,b,hb,eq,eq,u,fun _ => v⟩

theorem Ordered.lex_antisymm (h : Ordered T R) (e : Lex T R x y) (d : Lex T R y x) :
    x = y := by
  obtain ⟨a,_,b,_,c,_,d',_,rfl,rfl,p,q⟩ := e
  obtain ⟨u,_,v,_,w,_,t,_,e₁,e₂,r,s⟩ := d
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e₁
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e₂
  have he := h.antisymm p r
  exact ZFSet.pair_inj.mpr ⟨he,h.antisymm (q he) (s he.symm)⟩

theorem Ordered.lex_trans (h : Ordered T R) (e : Lex T R x y) (d : Lex T R y z) :
    Lex T R x z := by
  obtain ⟨a,ha,b,hb,c,_,w,_,ex,ey,p,q⟩ := e
  obtain ⟨u,_,v,_,f,hf,t,ht,ey',ez,r,s⟩ := d
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp (ey.symm.trans ey')
  refine ⟨a,ha,b,hb,f,hf,t,ht,ex,ez,h.trans p r,?_⟩
  rintro rfl
  have he := h.antisymm p r
  exact h.trans (q he) (s he.symm)

theorem Ordered.lex_least (h : Ordered T R) {A : Set V} (ha : ∀ x ∈ A, Fresh T R x)
    (hne : A.Nonempty) : ∃ x ∈ A, ∀ y ∈ A, Lex T R x y := by
  let B := {a : V | a ∈ T ∧ R a a ∧ ∃ b ∈ T, R b b ∧ ZFSet.pair a b ∈ A}
  have hb : B.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨_,_,a,ta,b,tb,rfl,ra,rb⟩ := ha x hx
    exact ⟨a,ta,ra,b,tb,rb,hx⟩
  obtain ⟨a,⟨ta,_,b,tb,rb,hab⟩,hmin⟩ := h.least B (fun _ h' => h'.2.1) hb
  let D := {d : V | d ∈ T ∧ R d d ∧ ZFSet.pair a d ∈ A}
  obtain ⟨d,⟨td,_,had⟩,hmin'⟩ := h.least D (fun _ h' => h'.2.1) ⟨b,tb,rb,hab⟩
  refine ⟨_,had,fun y hy => ?_⟩
  obtain ⟨_,_,u,tu,v,tv,rfl,ru,rv⟩ := ha y hy
  refine ⟨a,ta,d,td,u,tu,v,tv,rfl,rfl,hmin u ⟨tu,ru,v,tv,rv,hy⟩,?_⟩
  rintro rfl
  exact hmin' v ⟨tv,rv,hy⟩

theorem next_diag : Next T R x x ↔ R x x ∨ Fresh T R x :=
  ⟨fun e => e.imp_right And.left,fun e => e.imp_right fun a => ⟨a,Or.inr ⟨a,a.lex⟩⟩⟩

theorem Ordered.next (h : Ordered T R) : Ordered T (Next T R) := by
  constructor
  · rintro x y (e|⟨hy,hx⟩)
    · exact h.inside e
    · exact ⟨hx.elim (fun e => (h.inside e).1) (fun e => e.1.1),hy.1⟩
  · rintro x y (e|⟨hy,hx⟩)
    · exact ⟨Or.inl (h.diag e).1,Or.inl (h.diag e).2⟩
    · exact ⟨next_diag.mpr (hx.imp_right And.left),next_diag.mpr (Or.inr hy)⟩
  · intro x y e d
    rcases e with e|⟨hy,hx⟩
    · exact h.antisymm e (d.resolve_right fun hn => hn.1.2.1 (h.diag e).1)
    obtain ⟨hx',hy'⟩ := d.resolve_left fun f => hy.2.1 (h.diag f).1
    exact h.lex_antisymm (hx.resolve_left hx'.2.1).2 (hy'.resolve_left hy.2.1).2
  · intro x y z e d
    rcases d with d|⟨hz,hy⟩
    · exact Or.inl (h.trans (e.resolve_right fun hn => hn.1.2.1 (h.diag d).1) d)
    refine Or.inr ⟨hz,?_⟩
    rcases e with e|⟨hy',hx⟩
    · exact Or.inl (h.diag e).1
    · exact hx.imp_right fun f => ⟨f.1,h.lex_trans f.2 (hy.resolve_left hy'.2.1).2⟩
  · intro A ha hn
    by_cases ex : (A ∩ {x | R x x}).Nonempty
    · obtain ⟨x,⟨hx,e⟩,hm⟩ := h.least (A ∩ {x | R x x}) (fun _ t => t.2) ex
      refine ⟨x,hx,fun y hy => ?_⟩
      rcases next_diag.mp (ha y hy) with d|d
      · exact Or.inl (hm y ⟨hy,d⟩)
      · exact Or.inr ⟨d,Or.inl e⟩
    · have new (x) (hx : x ∈ A) := (next_diag.mp (ha x hx)).resolve_left
        (fun e => ex ⟨x,hx,e⟩)
      obtain ⟨x,hx,hm⟩ := h.lex_least new hn
      exact ⟨x,hx,fun y hy => Or.inr ⟨new y hy,Or.inr ⟨new x hx,hm y hy⟩⟩⟩

theorem pair_next (h : Ordered T R) (hx : R x x) (hy : R y y) (hp : ZFSet.pair x y ∈ T) :
    Next T R (ZFSet.pair x y) (ZFSet.pair x y) := by
  apply next_diag.mpr
  exact or_iff_not_imp_left.mpr fun he => ⟨hp,he,x,(h.inside hx).1,y,(h.inside hy).1,rfl,hx,hy⟩

end Idempotent_Ultrafilters.Universe.SeedOrder
