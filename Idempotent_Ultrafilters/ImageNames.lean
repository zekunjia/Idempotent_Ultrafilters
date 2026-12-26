module

public import Idempotent_Ultrafilters.SubsetNames

/-! # Functional images at the level of names -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set Formula

universe u

variable {P : Type u} [Preorder P] {D : Set (Name P)} {G : Set P} {n : ℕ}

def bind (a b : ZFSet.{u}) (e : Fin n → ZFSet.{u}) : Fin (n+2) → ZFSet.{u} :=
  Fin.cons b (Fin.cons a e)

def Graph (M : Set ZFSet.{u}) (φ : Formula (n+2)) (a : Fin n → ZFSet.{u}) (x y : ZFSet.{u}) :=
  φ.sat M (bind x y a)

def Replaces (M : Set ZFSet.{u}) :=
  ∀ n (φ : Formula (n+2)) (a : Fin n → ZFSet.{u}), (∀ i, a i ∈ M) →
    ∀ u ∈ M, (∀ x ∈ u, ∃! y, y ∈ M ∧ Graph M φ a x y) →
      ∃ v ∈ M, ∀ y, y ∈ v ↔ y ∈ M ∧ ∃ x ∈ u, Graph M φ a x y

namespace Name

def edge (D : Set (Name P)) (φ : Formula (n+2)) (e : Fin n → Name P) (x y : Name P) :=
  φ.compile D (Fin.cons y (Fin.cons x e))

theorem edge_iff {x y : Name P} {e : Fin n → Name P}
    (hg : IsFilter G) (hm : Meets G (catalogue D)) (hx : x ∈ D) (hy : y ∈ D)
    (he : ∀ i, e i ∈ D) (φ : Formula (n+2)) :
    Graph (model D G) φ (eval G e) (x.val G) (y.val G) ↔
      ∃ p ∈ G, (edge D φ e x y).forces p := by
  have h := truth (φ := φ) hg (catalogue_meets hm (cons_mem hy (cons_mem hx he)))
  rw [eval_cons,eval_cons] at h
  exact h

/-- Each output edge has an input below whose label it is forced.
Conversely an input and a condition forcing a witness have an output
edge at that condition. The output name is independent of the filter. -/
structure ImageBook (D : Set (Name P)) (φ : Formula (n+2)) (e : Fin n → Name P)
    (x y : Name P) : Prop where
  sound : ∀ j, ∃ i, y.label j ≤ x.label i ∧
    (edge D φ e (x.sub i) (y.sub j)).forces (y.label j)
  cover : ∀ i p, p ≤ x.label i → (∃ t ∈ D, (edge D φ e (x.sub i) t).forces p) →
    ∃ j, y.label j = p ∧ (edge D φ e (x.sub i) (y.sub j)).forces p

/-- There is always a small name satisfying the two requirements.
Membership of such a name in the chosen ground domain is a separate issue. -/
theorem image_exists (D : Set (Name P)) (φ : Formula (n+2)) (e : Fin n → Name P)
    (x : Name P) : ∃ y, ImageBook D φ e x y ∧ ∀ j, y.sub j ∈ D := by
  let J := Σ i : x.index, {p : P // p ≤ x.label i ∧
    ∃ t ∈ D, (edge D φ e (x.sub i) t).forces p}
  choose t ht he using fun j : J => j.2.property.2
  let y : Name P := ⟨J,fun j => j.2.val,t⟩
  refine ⟨y,⟨fun j => ⟨j.1,j.2.property.1,he j⟩,?_⟩,ht⟩
  intro i p hp h
  exact ⟨⟨i,p,hp,h⟩,rfl,he ⟨i,p,hp,h⟩⟩

theorem ImageBook.val_iff {x y : Name P} {e : Fin n → Name P} {φ : Formula (n+2)}
    (h : ImageBook D φ e x y) (hd : Hereditary D)
    (hg : IsFilter G) (hm : Meets G (catalogue D))
    (he : ∀ i, e i ∈ D) (hx : x ∈ D) (hy : y ∈ D)
    (hu : ∀ u ∈ x.val G, ∃! z, z ∈ model D G ∧ Graph (model D G) φ (eval G e) u z)
    (z : ZFSet.{u}) :
    z ∈ y.val G ↔ z ∈ model D G ∧ ∃ u ∈ x.val G, Graph (model D G) φ (eval G e) u z := by
  constructor
  · intro hz
    obtain ⟨j,hj,rfl⟩ := mem_val.mp hz
    obtain ⟨i,hij,he'⟩ := h.sound j
    exact ⟨mem_image_of_mem _ (hd _ hy j),_,mem_val.mpr ⟨i,hg.upward hj hij,rfl⟩,
      (edge_iff hg hm (hd _ hx i) (hd _ hy j) he φ).mpr ⟨_,hj,he'⟩⟩
  · rintro ⟨⟨t,ht,rfl⟩,u,hu',hr⟩
    obtain ⟨i,hi,rfl⟩ := mem_val.mp hu'
    obtain ⟨p,hp,hf⟩ := (edge_iff hg hm (hd _ hx i) ht he φ).mp hr
    obtain ⟨q,hq,ha,hb⟩ := hg.common hi hp
    obtain ⟨j,hj,hf'⟩ := h.cover i q ha ⟨t,ht,(edge D φ e _ t).stronger hb hf⟩
    have h' := (edge_iff hg hm (hd _ hx i) (hd _ hy j) he φ).mpr ⟨_,hq,hf'⟩
    exact mem_val.mpr ⟨j,hj.symm ▸ hq,(hu _ hu').unique
      ⟨mem_image_of_mem _ (hd _ hy j),h'⟩ ⟨mem_image_of_mem _ ht,hr⟩⟩

end Name

theorem replacement (hd : Hereditary D) (hg : IsFilter G) (hm : Meets G (catalogue D))
    (hc : ∀ n (φ : Formula (n+2)) (e : Fin n → Name P), (∀ i, e i ∈ D) →
      ∀ x ∈ D, ∃ y ∈ D, Name.ImageBook D φ e x y) : Replaces (model D G) := by
  rintro n φ a ha _ ⟨x,hx,rfl⟩ hu
  choose e he hv using ha
  obtain ⟨y,hy,h⟩ := hc n φ e he x hx
  have ea : eval G e = a := funext hv
  rw [← ea] at hu ⊢
  exact ⟨_,mem_image_of_mem _ hy,h.val_iff hd hg hm he hx hy hu⟩

end Idempotent_Ultrafilters.ForcingName
