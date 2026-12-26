module

public import Idempotent_Ultrafilters.LevelInitial

/-!
# The order determined by least names

A value precedes another exactly when one of its names precedes all
names of the other value. Once the latter has a representation, this
criterion is absolute between an initial segment and the full order.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

def ComesFirst (I : Type) [LinearOrder I] [WellFoundedLT I] (x y : ZFSet.{0}) : Prop :=
  y ∈ domain I ∧ ∃ t : Name I, t.Valid ∧ value t = x ∧
    ∀ u : Name I, u.Valid → value u = y → t.Before u

variable {I J : Type} [LinearOrder I] [LinearOrder J] [WellFoundedLT I] [WellFoundedLT J]
  {x y z : ZFSet.{0}}

theorem ComesFirst.left (h : ComesFirst I x y) : x ∈ domain I := by
  obtain ⟨_,t,ht,e,_⟩ := h
  exact ⟨t,ht,e⟩

theorem ComesFirst.trans (h : ComesFirst I x y) (g : ComesFirst I y z) :
    ComesFirst I x z := by
  obtain ⟨_,t,ht,et,bt⟩ := h
  obtain ⟨hz,u,hu,eu,bu⟩ := g
  exact ⟨hz,t,ht,et,fun v hv ev => Name.before_trans (bt u hu eu) (bu v hv ev)⟩

theorem ComesFirst.ne (h : ComesFirst I x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,t,ht,et,b⟩ := h
  exact Name.before_irrefl t (b t ht et)

theorem ComesFirst.mono (h : ComesFirst I x y) (f : I ≤i J) : ComesFirst J x y := by
  obtain ⟨hy,t,ht,et,b⟩ := h
  refine ⟨domain_mono f hy,t.map f,(Name.valid_initial f t).mpr ht,
    (value_map f ht).trans et,?_⟩
  intro u hu eu
  rcases lt_or_ge (f t.level) u.level with lt | le
  · exact Or.inl (by rw [Name.map_level]; exact lt)
  obtain ⟨v,hv,rfl⟩ := Name.pullback f hu le
  exact (Name.before_initial f t v).mpr (b v hv ((value_map f hv).symm.trans eu))

theorem comesFirst_iff (f : I ≤i J) (hy : y ∈ domain I) :
    ComesFirst J x y ↔ ComesFirst I x y := by
  refine ⟨?_,fun h => h.mono f⟩
  rintro ⟨_,t,ht,et,b⟩
  refine ⟨hy,?_⟩
  obtain ⟨u,hu,eu⟩ := hy
  have htu := b (u.map f) ((Name.valid_initial f u).mpr hu) ((value_map f hu).trans eu)
  have hl : t.level ≤ f u.level := by
    rw [← Name.map_level f u]
    exact htu.elim le_of_lt fun e => e.1.le
  obtain ⟨w,hw,rfl⟩ := Name.pullback f ht hl
  refine ⟨w,hw,(value_map f hw).symm.trans et,fun v hv ev => ?_⟩
  exact (Name.before_initial f w v).mp
    (b (v.map f) ((Name.valid_initial f v).mpr hv) ((value_map f hv).trans ev))

theorem least_name (hx : x ∈ domain I) :
    ∃ t : Name I, t.Valid ∧ value t = x ∧
      ∀ u : Name I, u.Valid → value u = x → ¬ u.Before t := by
  obtain ⟨t,⟨ht,et⟩,least⟩ := Name.before_wf.has_min
    {u : Name I | u.Valid ∧ value u = x} hx
  exact ⟨t,ht,et,fun u hu eu => least u ⟨hu,eu⟩⟩

theorem comesFirst_tri (hx : x ∈ domain I) (hy : y ∈ domain I) :
    ComesFirst I x y ∨ x = y ∨ ComesFirst I y x := by
  obtain ⟨t,ht,et,lt⟩ := least_name hx
  obtain ⟨u,hu,eu,lu⟩ := least_name hy
  rcases Name.before_tri t u with h | rfl | h
  · left
    refine ⟨hy,t,ht,et,fun v hv ev => ?_⟩
    rcases Name.before_tri u v with e | rfl | e
    · exact Name.before_trans h e
    · exact h
    · exact (lu v hv ev e).elim
  · exact Or.inr (Or.inl (et.symm.trans eu))
  · right
    right
    refine ⟨hx,u,hu,eu,fun v hv ev => ?_⟩
    rcases Name.before_tri t v with e | rfl | e
    · exact Name.before_trans h e
    · exact h
    · exact (lt v hv ev e).elim

end Idempotent_Ultrafilters.Constructible
