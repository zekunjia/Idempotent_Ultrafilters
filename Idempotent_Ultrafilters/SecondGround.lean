module

public import Idempotent_Ultrafilters.SecondAxioms

/-! # Finite ground refutations with two sorts of witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Ground

/-- A name can serve as a number or a set. Only an epsilon application
has a nonempty set interpretation. No equation or equality for sets is used. -/
inductive Name where
  | zero
  | succ (a : Name)
  | un {f : ℕ → ℕ} (h : Primrec f) (a : Name)
  | bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (a b : Name)
  | eps (p : Form) (v w : List Name)

def name (v : List Name) : Term → Name
  | .var i => v[i]?.getD .zero
  | .zero => .zero
  | .succ p => .succ (name v p)
  | .un h p => .un h (name v p)
  | .bin h p q => .bin h (name v p) (name v q)

inductive Atom where
  | eq (a b : Name)
  | mem (a x : Name)
  | number (p : Form) (v w : List Name)
  | subset (p : Form) (v w : List Name)

inductive Clause where
  | atom (a : Atom)
  | neg (p : Clause)
  | both (p q : Clause)

namespace Clause

def Sat (d : Atom → Prop) : Clause → Prop
  | .atom a => d a
  | .neg p => ¬ p.Sat d
  | .both p q => p.Sat d ∧ q.Sat d

def imp (p q : Clause) := (p.both q.neg).neg

theorem sat_imp (d : Atom → Prop) (p q : Clause) :
    (p.imp q).Sat d ↔ (p.Sat d → q.Sat d) := by
  simp only [imp,Sat]
  tauto

def eq (a b : Name) := atom (.eq a b)
def mem (a x : Name) := atom (.mem a x)

end Clause

def expand (v w : List Name) : Form → Clause
  | .eq p q => .eq (name v p) (name v q)
  | .mem p i => .mem (name v p) (w[i]?.getD .zero)
  | .neg p => .neg (expand v w p)
  | .both p q => .both (expand v w p) (expand v w q)
  | .ex p => .atom (.number p v w)
  | .setEx p => .atom (.subset p v w)

open Clause

/-- The witness rules are equisatisfiable Skolem expansions. All other
instances of the quantified body give implications in the other direction. -/
inductive Rule (H : List Form) : Clause → Prop where
  | input {p} : p ∈ H → Rule H (expand [] [] p)
  | scheme {p} : Scheme.Axiom p → ∀ v w, Rule H (expand v w p)
  | refl (a) : Rule H (eq a a)
  | symm (a b) : Rule H ((eq a b).imp (eq b a))
  | trans (a b c) : Rule H (((eq a b).both (eq b c)).imp (eq a c))
  | succ (a b) : Rule H ((eq a b).imp (eq a.succ b.succ))
  | un {f : ℕ → ℕ} (h : Primrec f) (a b) :
      Rule H ((eq a b).imp (eq (.un h a) (.un h b)))
  | bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (a b c d) :
      Rule H (((eq a b).both (eq c d)).imp (eq (.bin h a c) (.bin h b d)))
  | mem (a b x) : Rule H (((eq a b).both (Clause.mem a x)).imp (Clause.mem b x))
  | empty (a) : Rule H (Clause.mem a .zero).neg
  | introN (p v w a) :
      Rule H ((expand (a::v) w p).imp (expand v w p.ex))
  | chooseN (p v w) :
      Rule H ((expand v w p.ex).imp (expand (.eps p v w::v) w p))
  | introS (p v w x) :
      Rule H ((expand v (x::w) p).imp (expand v w p.setEx))
  | chooseS (p v w) :
      Rule H ((expand v w p.setEx).imp (expand v (.eps p v w::w) p))

/-- A propositional proof by truth table from finitely many instances.
Each clause mentions only finitely many propositional letters. -/
def Proof (H : List Form) (p : Form) :=
  ∃ L : List Clause, (∀ c ∈ L, Rule H c) ∧ ∀ d : Atom → Prop,
    (∀ c ∈ L, c.Sat d) → (expand [] [] p).Sat d

end Ground

end Idempotent_Ultrafilters.Higher.Second
