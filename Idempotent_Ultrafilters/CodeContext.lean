module

public import Idempotent_Ultrafilters.LevelNumber
public import Idempotent_Ultrafilters.PlainLanguage

/-! # Variable environments for quantification over coded objects -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Mixed Bases

class Coded (α : Type) where
  code : α → ℕ
  inj : Function.Injective code

export Coded (code)

instance : Coded ℕ := ⟨id, Function.injective_id⟩
instance : Coded Form := ⟨Form.number, Form.number_injective⟩
instance {α β : Type} [Coded α] [Coded β] : Coded (α × β) where
  code p := cell (code p.1) (code p.2)
  inj := by
    intro x y h
    obtain ⟨a,b⟩ := cell_injective h
    exact Prod.ext (Coded.inj a) (Coded.inj b)

structure Ctx (A : Type) where
  n : ℕ
  r : ℕ
  env : A → Tuple n r → Prop

variable {A α : Type} [Coded α] (c : Ctx A)

abbrev Ctx.num (β : Type) [Coded β] : Ctx (A × β) where
  n := c.n + 1
  r := c.r
  env p v := c.env p.1 (restNat v) ∧ v.1 0 = code p.2

abbrev Ctx.set (β : Type) [Coded β] : Ctx (A × Set β) where
  n := c.n
  r := c.r + 1
  env p v := c.env p.1 (restSet v) ∧ ∀ x, x ∈ p.2 ↔ code x ∈ v.2 0

def D (P : A → Prop) : Prop :=
  ∃ Q : Tuple c.n c.r → Prop, PlainRelation Q ∧ ∀ a v, c.env a v → (P a ↔ Q v)

def T (x : A → α) : Prop :=
  ∃ t : Term c.n, ∀ a v, c.env a v → t.eval v.1 = code (x a)

def S (X : A → Set α) : Prop :=
  ∃ i : Fin c.r, ∀ a v, c.env a v → ∀ x, x ∈ X a ↔ code x ∈ v.2 i

class Sorted (β : Type) [Coded β] : Prop where
  test : ∀ {B : Type} {d : Ctx B} {x : B → ℕ}, T d x → D d fun b => x b ∈ Set.range (code (α := β))

end Idempotent_Ultrafilters.Constructible
