module

public import Idempotent_Ultrafilters.CodeForms
public import Idempotent_Ultrafilters.CodeList

/-! # Arithmetic codes of names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Bases

variable {A : Type} {c : Ctx A}

def Name.number : Name ℕ → ℕ
  | .base i φ => cell 0 (cell i φ.number)
  | .arg t u => cell 1 (cell t.number u.number)

theorem Name.number_injective : Function.Injective Name.number := by
  intro t
  induction t with
  | base i φ =>
    intro s
    cases s with
    | base j ψ =>
      intro e
      obtain ⟨a,b⟩ := cell_injective (cell_injective e).2
      rw [a, Form.number_injective b]
    | arg _ _ =>
      intro e
      exact absurd (cell_injective e).1 (by decide)
  | arg t u ih jh =>
    intro s
    cases s with
    | base _ _ =>
      intro e
      exact absurd (cell_injective e).1 (by decide)
    | arg _ _ =>
      intro e
      obtain ⟨a,b⟩ := cell_injective (cell_injective e).2
      rw [ih a,jh b]

instance : Coded (Name ℕ) := ⟨Name.number,Name.number_injective⟩

theorem T.base {i : A → ℕ} {φ : A → Form} (hi : T c i) (hf : T c φ) :
    T c fun a => Name.base (i a) (φ a) := (T.const 0).cell (hi.cell hf.encode)

theorem T.arg {t u : A → Name ℕ} (ht : T c t) (hu : T c u) :
    T c fun a => Name.arg (t a) (u a) := (T.const 1).cell (ht.encode.cell hu.encode)

def NameClosed (W : Set ℕ) : Prop :=
  (∀ i (φ : Form), cell 0 (cell i φ.number) ∈ W) ∧
  ∀ i j, i ∈ W → j ∈ W → cell 1 (cell i j) ∈ W

theorem name_range_iff (i : ℕ) :
    i ∈ Set.range (code (α := Name ℕ)) ↔ ∀ W, NameClosed W → i ∈ W := by
  constructor
  · rintro ⟨t,rfl⟩ W ⟨hb,hg⟩
    induction t with
    | base i φ => exact hb i φ
    | arg t u ih jh => exact hg _ _ ih jh
  · intro h
    apply h (Set.range (code (α := Name ℕ)))
    refine ⟨fun i φ => ⟨.base i φ,rfl⟩,?_⟩
    rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩
    exact ⟨.arg t u,rfl⟩

theorem D.nameClosed {W : A → Set ℕ} (hw : S c W) : D c fun a => NameClosed (W a) := by
  unfold NameClosed
  apply D.conj
  · apply D.all
    apply D.all
    have i := T.var (c := c) (α := ℕ)
    have φ := T.var (c := c.num ℕ) (α := Form)
    exact ((T.const 0).cell (i.num.cell φ.encode)).mem hw.num.num
  · apply D.all
    apply D.all
    have i := T.var (c := c) (α := ℕ)
    have j := T.var (c := c.num ℕ) (α := ℕ)
    exact (i.num.mem hw.num.num).imp ((j.mem hw.num.num).imp
      (((T.const 1).cell (i.num.cell j)).mem hw.num.num))

instance : Sorted (Name ℕ) where
  test := by
    intro B d x hx
    have t : D d fun b => ∀ W, NameClosed W → x b ∈ W := by
      apply D.allSet
      exact (D.nameClosed S.var).imp (hx.set.mem S.var)
    exact t.congr fun _ => name_range_iff _

end Idempotent_Ultrafilters.Constructible
