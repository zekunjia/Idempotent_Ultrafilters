module

public import Idempotent_Ultrafilters.CodeLogic

/-! # Recognition of finite formula codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Mixed Bases

variable {A α β : Type} [Coded α] [Coded β] {c : Ctx A}
  {x y : A → α} {f g : A → ℕ} {X : A → Set α} {P Q : A → Prop}

variable {p q : A → Form}

theorem T.fmem (h : T c f) (k : T c g) : T c fun a => Form.mem (f a) (g a) :=
  (T.const 0).cell (h.cell k)

theorem T.feq (h : T c f) (k : T c g) : T c fun a => Form.eq (f a) (g a) :=
  (T.const 1).cell (h.cell k)

theorem T.fneg (h : T c p) : T c fun a => Form.neg (p a) :=
  (T.const 2).cell h.encode

theorem T.fconj (h : T c p) (k : T c q) : T c fun a => Form.conj (p a) (q a) :=
  (T.const 3).cell (h.encode.cell k.encode)

theorem T.fex (h : T c p) : T c fun a => Form.ex (p a) :=
  (T.const 4).cell h.encode

def Form.Shut (Z : Set ℕ) : Prop :=
  (∀ i j, cell 0 (cell i j) ∈ Z) ∧
  (∀ i j, cell 1 (cell i j) ∈ Z) ∧
  (∀ k ∈ Z, cell 2 k ∈ Z) ∧
  (∀ k ∈ Z, ∀ l ∈ Z, cell 3 (cell k l) ∈ Z) ∧
  (∀ k ∈ Z, cell 4 k ∈ Z)

theorem Form.recognize (n : ℕ) :
    n ∈ Set.range (code (α := Form)) ↔ ∀ Z : Set ℕ, Shut Z → n ∈ Z := by
  constructor
  · rintro ⟨p,rfl⟩ Z h
    induction p with
    | mem i j => exact h.1 i j
    | eq i j => exact h.2.1 i j
    | neg _ ih => exact h.2.2.1 _ ih
    | conj _ _ ih jh => exact h.2.2.2.1 _ ih _ jh
    | ex _ ih => exact h.2.2.2.2 _ ih
  · intro h
    apply h
    refine ⟨fun i j => ⟨.mem i j,rfl⟩, fun i j => ⟨.eq i j,rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨p,rfl⟩; exact ⟨p.neg,rfl⟩
    · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩; exact ⟨p.conj q,rfl⟩
    · rintro _ ⟨p,rfl⟩; exact ⟨p.ex,rfl⟩

theorem D.shut {Z : A → Set ℕ} (h : S c Z) : D c fun a => Form.Shut (Z a) := by
  unfold Form.Shut
  apply D.conj
  · apply D.all; apply D.all
    exact ((T.const 0).cell (T.var.num.cell T.var)).mem h.num.num
  apply D.conj
  · apply D.all; apply D.all
    exact ((T.const 1).cell (T.var.num.cell T.var)).mem h.num.num
  apply D.conj
  · apply D.all
    exact (T.var.mem h.num).imp (((T.const 2).cell T.var).mem h.num)
  apply D.conj
  · apply D.all
    apply D.imp (T.var.mem h.num)
    apply D.all
    exact (T.var.mem h.num.num).imp
      (((T.const 3).cell (T.var.num.cell T.var)).mem h.num.num)
  · apply D.all
    exact (T.var.mem h.num).imp (((T.const 4).cell T.var).mem h.num)

instance : Sorted Form where
  test := by
    intro B d z hz
    simp only [Form.recognize]
    apply D.allSet
    exact (D.shut S.var).imp (hz.set.mem S.var)

end Idempotent_Ultrafilters.Constructible
