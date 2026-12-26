module

public import Idempotent_Ultrafilters.LevelNaturalOrder

/-!
# Inductive descriptions of components and validity of names

A numerical relation can code a proposed ordering without satisfying
any order axioms. Both the component graphs and validity are specified
by closure under constructors, using no recursion along that relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

namespace Name

variable {α : Type}

/-- Closure rules for the graph of a component obtained by reading the
left spine of a name. -/
def GraphClosed (b : ℕ → Form → α) (g : Name ℕ → α → α)
    (X : Set (Name ℕ × α)) : Prop :=
  (∀ i φ, (base i φ,b i φ) ∈ X) ∧
    ∀ t u x, (t,x) ∈ X → (arg t u,g u x) ∈ X

theorem graph_iff {b : ℕ → Form → α} {g : Name ℕ → α → α} {f : Name ℕ → α}
    (hb : ∀ i φ, f (base i φ) = b i φ)
    (hg : ∀ t u, f (arg t u) = g u (f t)) (t : Name ℕ) (x : α) :
    f t = x ↔ ∀ X, GraphClosed b g X → (t,x) ∈ X := by
  constructor
  · rintro rfl X ⟨h₀,h₁⟩
    induction t with
    | base i φ => rw [hb]; exact h₀ i φ
    | arg t u ih _ => rw [hg]; exact h₁ t u _ ih
  · intro h
    apply h {p | f p.1 = p.2}
    refine ⟨hb,?_⟩
    intro a u y he
    change f a = y at he
    exact (hg a u).trans (congrArg (g u) he)

end Name

def Good (r : Set ℕ) (t : Name ℕ) : Prop := @Name.Valid ℕ ⟨L r⟩ t

def GoodClosed (r : Set ℕ) (X : Set (Name ℕ)) : Prop :=
  (∀ i φ, Name.base i φ ∈ X) ∧
    ∀ t u, t ∈ X → u ∈ X → L r u.level t.level → t.arg u ∈ X

theorem good_iff (r : Set ℕ) (t : Name ℕ) :
    Good r t ↔ ∀ X, GoodClosed r X → t ∈ X := by
  constructor
  · rintro h X ⟨h₀,h₁⟩
    induction t with
    | base i φ => exact h₀ i φ
    | arg t u ih jh => exact h₁ t u (ih h.1) (jh h.2.1) h.2.2
  · intro h
    exact h {u | Good r u} ⟨fun _ _ => trivial,fun _ _ a b c => ⟨a,b,c⟩⟩

end Idempotent_Ultrafilters.Constructible
