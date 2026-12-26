module

public import Idempotent_Ultrafilters.ForcingNameFormula

/-! # Operations on names and transitivity of evaluated domains -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set Formula

universe u

variable {P : Type u} {G : Set P} {D : Set (Name P)}

def Hereditary (D : Set (Name P)) := ∀ x ∈ D, ∀ i, x.sub i ∈ D

theorem Hereditary.transitive (hd : Hereditary D) {x y : ZFSet.{u}}
    (hx : x ∈ model D G) (hy : y ∈ x) : y ∈ model D G := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨i,_,rfl⟩ := Name.mem_val.mp hy
  exact mem_image_of_mem _ (hd _ ht i)

namespace Name

def collect {ι : Type u} (t : ι → Name P) : Name P := ⟨ι × P,Prod.snd,t ∘ Prod.fst⟩

theorem mem_collect {ι : Type u} {t : ι → Name P} (h : G.Nonempty) (y : ZFSet.{u}) :
    y ∈ (collect t).val G ↔ ∃ i, (t i).val G = y := by
  obtain ⟨p,hp⟩ := h
  rw [mem_val]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i.1,e⟩,fun ⟨i,e⟩ => ⟨(i,p),hp,e⟩⟩

def pair (x y : Name P) := collect (fun b : ULift.{u} Bool => if b.down then y else x)

theorem val_pair (h : G.Nonempty) (x y : Name P) :
    (pair x y).val G = {x.val G,y.val G} := by
  ext z
  rw [pair,mem_collect h,ZFSet.mem_pair]
  constructor
  · rintro ⟨⟨_|_⟩,e⟩
    · exact .inl e.symm
    · exact .inr e.symm
  · rintro (h|h)
    · exact ⟨⟨false⟩,h.symm⟩
    · exact ⟨⟨true⟩,h.symm⟩

variable [Preorder P]

def union (x : Name P) : Name P :=
  ⟨Σ i : x.index, Σ j : (x.sub i).index, {p : P // p ≤ x.label i ∧ p ≤ (x.sub i).label j},
    fun a => a.2.2.val,fun a => (x.sub a.1).sub a.2.1⟩

theorem val_union (hg : IsFilter G) (x : Name P) :
    x.union.val G = ZFSet.sUnion (x.val G) := by
  ext z
  rw [mem_val,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨⟨i,j,p,h,k⟩,hp,e⟩
    exact ⟨_,mem_val.mpr ⟨i,hg.upward hp h,rfl⟩,mem_val.mpr ⟨j,hg.upward hp k,e⟩⟩
  · rintro ⟨y,hy,hz⟩
    obtain ⟨i,hi,rfl⟩ := mem_val.mp hy
    obtain ⟨j,hj,e⟩ := mem_val.mp hz
    obtain ⟨p,hp,h,k⟩ := hg.common hi hj
    exact ⟨⟨i,j,p,h,k⟩,hp,e⟩

def restrict (x : Name P) (a : x.index → Assertion P) : Name P :=
  ⟨Σ i : x.index, {p : P // p ≤ x.label i ∧ (a i).forces p},
    fun b => b.2.val,fun b => x.sub b.1⟩

theorem mem_restrict {x : Name P} {a : x.index → Assertion P}
    (hg : IsFilter G) (hm : ∀ i, Meets G (a i).demands) (y : ZFSet.{u}) :
    y ∈ (x.restrict a).val G ↔
      ∃ i, x.label i ∈ G ∧ (x.sub i).val G = y ∧ (a i).holds G := by
  rw [mem_val]
  constructor
  · rintro ⟨⟨i,p,h,k⟩,hp,e⟩
    exact ⟨i,hg.upward hp h,e,((a i).truth G hg (hm i)).mpr ⟨p,hp,k⟩⟩
  · rintro ⟨i,hi,e,h⟩
    obtain ⟨r,hr,ht⟩ := ((a i).truth G hg (hm i)).mp h
    obtain ⟨p,hp,hle,he⟩ := hg.common hi hr
    exact ⟨⟨i,p,hle,(a i).stronger he ht⟩,hp,e⟩

variable {n : ℕ}

def cut (D : Set (Name P)) (x : Name P) (φ : Formula (n+1)) (e : Fin n → Name P) :=
  x.restrict fun i => φ.compile D (Fin.cons (x.sub i) e)

theorem cons_mem {α : Type*} {X : Set α} {x : α} {e : Fin n → α}
    (hx : x ∈ X) (he : ∀ i, e i ∈ X) :
    ∀ i, (Fin.cons x e : Fin (n+1) → α) i ∈ X := by
  intro i
  cases i using Fin.cases <;> simp [hx,he]

theorem mem_cut (hd : Hereditary D) (hg : IsFilter G) (hm : Meets G (catalogue D))
    {x : Name P} (hx : x ∈ D) (φ : Formula (n+1)) {e : Fin n → Name P}
    (he : ∀ i, e i ∈ D) (y : ZFSet.{u}) :
    y ∈ (cut D x φ e).val G ↔
      y ∈ x.val G ∧ φ.sat (model D G) (Fin.cons y (eval G e)) := by
  unfold cut
  rw [mem_restrict hg (fun i => catalogue_meets hm (cons_mem (hd _ hx i) he))]
  simp only [holds_iff,eval_cons]
  constructor
  · rintro ⟨i,hi,rfl,h⟩
    exact ⟨mem_val.mpr ⟨i,hi,rfl⟩,h⟩
  · rintro ⟨hy,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_val.mp hy
    exact ⟨i,hi,rfl,h⟩

end Name

variable [Preorder P]

def Separate (M : Set ZFSet.{u}) :=
  ∀ (n : ℕ) (φ : Formula (n+1)) (a : Fin n → ZFSet.{u}), (∀ i, a i ∈ M) →
    ∀ x ∈ M, ∃ z ∈ M, ∀ y, y ∈ z ↔ y ∈ x ∧ φ.sat M (Fin.cons y a)

theorem separation (hd : Hereditary D) (hg : IsFilter G) (hm : Meets G (catalogue D))
    (hc : ∀ (n : ℕ) (φ : Formula (n+1)) (e : Fin n → Name P), (∀ i, e i ∈ D) →
      ∀ x ∈ D, Name.cut D x φ e ∈ D) : Separate (model D G) := by
  rintro n φ a ha _ ⟨x,hx,rfl⟩
  choose e he hv using ha
  have ea : eval G e = a := funext hv
  refine ⟨_,mem_image_of_mem _ (hc n φ e he x hx),fun y => ?_⟩
  rw [← ea]
  exact Name.mem_cut hd hg hm hx φ he y

end Idempotent_Ultrafilters.ForcingName
