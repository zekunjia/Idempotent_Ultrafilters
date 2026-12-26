module

public import Idempotent_Ultrafilters.Generated
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Selective runs in games with finitely many states at each time -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped Classical symmDiff

theorem IsSelective.play {p : UF} (hp : IsSelective p) {α : Type}
    (z : α) (step : ℕ → α → α) (P : α → Set ℕ) (hP : ∀ x, P x ∈ p) :
    ∃ H ∈ p, ∃ a : ℕ → α, a 0 = z ∧
      (∀ i ∈ H, i ∈ P (a i) ∧ a (i+1) = step i (a i)) ∧
      (∀ i ∉ H, a (i+1) = a i) := by
  let S : ℕ → Set α := Nat.rec {z} (fun i A => A ∪ step i '' A)
  have fin (i : ℕ) : (S i).Finite := by
    induction i with
    | zero => exact finite_singleton z
    | succ n ih => exact ih.union (ih.image _)
  obtain ⟨H,hH,hd⟩ := hp.diagonal (fun i => ⋂ x ∈ S (i+1), P x)
    (fun i => (biInter_mem (fin (i+1))).mpr fun x _ => hP x)
  let W := H ∩ P z
  let a : ℕ → α := Nat.rec z (fun i b => if i ∈ W then step i b else b)
  have next (i : ℕ) : a (i+1) = if i ∈ W then step i (a i) else a i := rfl
  have reach (i : ℕ) : a i ∈ S i := by
    induction i with
    | zero => exact mem_singleton _
    | succ i ih =>
      rw [next]
      split
      · exact Or.inr ⟨_,ih,rfl⟩
      · exact Or.inl ih
  have good (i : ℕ) : ∀ j ∈ W, i ≤ j → j ∈ P (a i) := by
    induction i with
    | zero => exact fun _ hj _ => hj.2
    | succ i ih =>
      intro j hj hij
      by_cases hi : i ∈ W
      · exact mem_iInter₂.mp (hd i hi.1 j hj.1 hij) _ (reach (i+1))
      · rw [next,ite_eq_right hi]
        exact ih j hj (Nat.le_of_succ_le hij)
  exact ⟨W,inter_mem hH (hP z),a,rfl,fun i hi => ⟨good i i hi le_rfl,(next i).trans (ite_eq_left hi)⟩,
    fun i hi => (next i).trans (ite_eq_right hi)⟩

abbrev Mask := Set ℕ
abbrev Test := Mask → Prop

def Near (D x y : Mask) : Prop := ∀ i ∉ D, i ∈ x ↔ i ∈ y

def fill (D x y : Mask) : Mask := (x \ D) ∪ (y ∩ D)

def Local (v : UF) (a : Test) (x : Mask) : Prop :=
  ∃ D ∈ v, ∀ y, Near D x y → (a x ↔ a y)

def Regular (v : UF) (a : Test) : Prop :=
  ∀ D ∈ v, ∀ x, ∃ y, Near D x y ∧ Local v a y

variable {v : UF} {a b c : Test} {D E x y z : Mask}

theorem Near.refl (D x : Mask) : Near D x x := fun _ _ => Iff.rfl

theorem Near.symm (h : Near D x y) : Near D y x := fun i hi => (h i hi).symm

theorem Near.trans (h : Near D x y) (k : Near D y z) : Near D x z :=
  fun i hi => (h i hi).trans (k i hi)

theorem Near.mono (h : Near D x y) (k : D ⊆ E) : Near E x y :=
  fun i hi => h i (mt (@k i) hi)

theorem Near.xor {w : Mask} (h : Near D x y) (k : Near D z w) :
    Near D (x ∆ z) (y ∆ w) := by
  intro i hi
  simp only [mem_symmDiff,h i hi,k i hi]

theorem near_fill (D x y : Mask) : Near D x (fill D x y) := by
  intro i hi
  simp [fill,hi]

theorem Local.transport (h : Local v a x) :
    ∃ D ∈ v, ∀ y, Near D x y → Local v a y ∧ (a x ↔ a y) := by
  obtain ⟨D,hd,he⟩ := h
  refine ⟨D,hd,fun y hy => ⟨⟨D,hd,fun z hz => ?_⟩,he y hy⟩⟩
  exact (he y hy).symm.trans (he z (hy.trans hz))

end Idempotent_Ultrafilters.Selective
