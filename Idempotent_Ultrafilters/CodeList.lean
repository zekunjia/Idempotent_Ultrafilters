module

public import Idempotent_Ultrafilters.CodeLogic

/-!
# Arithmetic codes for lists

Zero represents the empty list. A nonempty list uses the successor of
the paired head and tail codes. Membership in the range is determined
by closure under these operations, using a single set quantifier.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Bases

variable {A α : Type} [Coded α] {c : Ctx A}

def listNumber : List α → ℕ
  | [] => 0
  | x :: l => cell (code x) (listNumber l) + 1

theorem listNumber_injective : Function.Injective (listNumber (α := α)) := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp [listNumber]
  | cons x l ih =>
    intro m
    cases m with
    | nil => simp [listNumber]
    | cons y m =>
      intro e
      obtain ⟨e₁,e₂⟩ := cell_injective (Nat.succ.inj e)
      rw [Coded.inj e₁,ih e₂]

instance : Coded (List α) := ⟨listNumber,listNumber_injective⟩

theorem T.nil : T c (fun _ => ([] : List α)) := T.const 0

theorem T.cons {x : A → α} {l : A → List α} (hx : T c x) (hl : T c l) :
    T c fun a => x a :: l a :=
  (hx.encode.cell hl.encode).add (T.const 1)

def ListClosed (α : Type) [Coded α] (W : Set ℕ) :=
  0 ∈ W ∧ ∀ x : α, ∀ n ∈ W, cell (code x) n + 1 ∈ W

theorem list_range_iff (α : Type) [Coded α] (i : ℕ) :
    i ∈ Set.range (code (α := List α)) ↔ ∀ W, ListClosed α W → i ∈ W := by
  constructor
  · rintro ⟨l,rfl⟩ W ⟨hz,hs⟩
    induction l with
    | nil => exact hz
    | cons x l ih => exact hs x _ ih
  · intro he
    apply he (Set.range (code (α := List α)))
    refine ⟨⟨[],rfl⟩,?_⟩
    rintro x _ ⟨l,rfl⟩
    exact ⟨x :: l,rfl⟩

theorem D.list_closed (α : Type) [Coded α] [Sorted α] {W : A → Set ℕ} (hw : S c W) :
    D c (fun a => ListClosed α (W a)) := by
  unfold ListClosed
  apply ((T.const 0).mem hw).conj
  apply D.all
  apply D.all
  have x := T.var (c := c) (α := α)
  have n := T.var (c := c.num α) (α := ℕ)
  exact (n.mem hw.num.num).imp (((x.num.encode.cell n).add (T.const 1)).mem hw.num.num)

instance [Sorted α] : Sorted (List α) where
  test := by
    intro B d x hx
    have t : D d fun b => ∀ W, ListClosed α W → x b ∈ W := by
      apply D.allSet
      exact (D.list_closed α S.var).imp (hx.set.mem S.var)
    exact t.congr fun _ => list_range_iff α _

end Idempotent_Ultrafilters.Constructible
