module

public import Idempotent_Ultrafilters.LevelSyntax

/-!
# Satisfaction on a presented level

Variables are read from the assignment list, with the most recently
bound variable first. An atomic assertion with an absent argument is
false. A presentation need not have unique representatives: equality
itself is interpreted by a binary relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.Form

def Holds {α : Type*} (D : Set α) (E R : α → α → Prop) : Form → List α → Prop
  | .mem i j, a => ∃ x y, a[i]? = some x ∧ a[j]? = some y ∧ R x y
  | .eq i j, a => ∃ x y, a[i]? = some x ∧ a[j]? = some y ∧ E x y
  | .neg φ, a => ¬φ.Holds D E R a
  | .conj φ ψ, a => φ.Holds D E R a ∧ ψ.Holds D E R a
  | .ex φ, a => ∃ x ∈ D, φ.Holds D E R (x :: a)

variable {α β : Type*} {D U : Set α} {B : Set β}
  {E R : α → α → Prop} {F S : β → β → Prop}

private theorem atom_map (f : α → β)
    (hr : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ S (f x) (f y))
    (a : List α) (ha : ∀ x ∈ a, x ∈ U) (i j : ℕ) :
    (∃ x y, a[i]? = some x ∧ a[j]? = some y ∧ R x y) ↔
      ∃ x y, (a.map f)[i]? = some x ∧ (a.map f)[j]? = some y ∧ S x y := by
  simp only [List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨_,_,⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,
      (hr x (ha _ (List.mem_of_getElem? hx)) y (ha _ (List.mem_of_getElem? hy))).mp e⟩
  · rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,e⟩
    exact ⟨x,y,hx,hy,
      (hr x (ha _ (List.mem_of_getElem? hx)) y (ha _ (List.mem_of_getElem? hy))).mpr e⟩

/-- The relations need only be preserved and reflected on a set covering
both the quantifier domain and the parameters. -/
theorem holds_map_within (f : α → β) (im : f '' D = B) (hd : D ⊆ U)
    (he : ∀ x ∈ U, ∀ y ∈ U, E x y ↔ F (f x) (f y))
    (hr : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ S (f x) (f y))
    (φ : Form) (a : List α) (ha : ∀ x ∈ a, x ∈ U) :
    φ.Holds D E R a ↔ φ.Holds B F S (a.map f) := by
  induction φ generalizing a with
  | mem i j => exact atom_map f hr a ha i j
  | eq i j => exact atom_map f he a ha i j
  | neg φ ih => exact not_congr (ih a ha)
  | conj φ ψ ih jh => exact and_congr (ih a ha) (jh a ha)
  | ex φ ih =>
    have cons (x) (hx : x ∈ D) : ∀ y ∈ x :: a, y ∈ U := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hd hx
      · exact ha _ hy
    rw [Holds,Holds]
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨f x,im ▸ Set.mem_image_of_mem f hx,(ih _ (cons x hx)).mp e⟩
    · rintro ⟨y,hy,e⟩
      rw [← im] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,hx,(ih _ (cons x hx)).mpr e⟩

theorem holds_map_on (f : α → β) (im : f '' D = B)
    (he : ∀ x ∈ D, ∀ y ∈ D, E x y ↔ F (f x) (f y))
    (hr : ∀ x ∈ D, ∀ y ∈ D, R x y ↔ S (f x) (f y))
    (φ : Form) (a : List α) (ha : ∀ x ∈ a, x ∈ D) :
    φ.Holds D E R a ↔ φ.Holds B F S (a.map f) :=
  holds_map_within f im (Set.Subset.refl D) he hr φ a ha

theorem holds_map (f : α → β) (im : f '' D = B)
    (he : ∀ x y, E x y ↔ F (f x) (f y)) (hr : ∀ x y, R x y ↔ S (f x) (f y))
    (φ : Form) (a : List α) : φ.Holds D E R a ↔ φ.Holds B F S (a.map f) :=
  holds_map_within f im (Set.subset_univ D) (fun x _ y _ => he x y)
    (fun x _ y _ => hr x y) φ a (fun _ _ => trivial)

end Idempotent_Ultrafilters.Constructible.Form
