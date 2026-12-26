module

public import Idempotent_Ultrafilters.ForcingNameFormula
public import Idempotent_Ultrafilters.BasisCode
public import Mathlib.Data.List.Shortlex

/-! # Finite definitions with parameters at earlier levels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

inductive Form where
  | mem : ℕ → ℕ → Form
  | eq : ℕ → ℕ → Form
  | neg : Form → Form
  | conj : Form → Form → Form
  | ex : Form → Form
  deriving Countable

inductive Name (I : Type) where
  | base : I → Form → Name I
  | arg : Name I → Name I → Name I
  deriving Countable

variable {I J : Type}

def Name.level : Name I → I
  | .base i _ => i
  | .arg t _ => t.level

def Name.form : Name I → Form
  | .base _ φ => φ
  | .arg t _ => t.form

def Name.params : Name I → List (Name I)
  | .base _ _ => []
  | .arg t u => u :: t.params

def Name.map (f : I → J) : Name I → Name J
  | .base i φ => .base (f i) φ
  | .arg t u => .arg (t.map f) (u.map f)

def Name.Valid [LT I] : Name I → Prop
  | .base _ _ => True
  | .arg t u => t.Valid ∧ u.Valid ∧ u.level < t.level

end Idempotent_Ultrafilters.Constructible
