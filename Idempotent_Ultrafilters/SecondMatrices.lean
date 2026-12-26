module

public import Idempotent_Ultrafilters.NumericalTableList

/-! # Number and set parameters for quantifier-free matrices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

/-- Numerical symbols need not be interpreted on the standard natural numbers.
There is only one other sort: an arbitrary family of subsets of the numbers. -/
structure System where
  Num : Type
  sets : Set (Set Num)
  zero : Num
  succ : Num → Num
  un : ∀ {f : ℕ → ℕ}, Primrec f → Num → Num
  bin : ∀ {f : ℕ → ℕ → ℕ}, Primrec₂ f → Num → Num → Num

namespace System

variable (S : System)

abbrev pair := S.bin Primrec₂.natPair
abbrev left := S.un (Primrec.fst.comp Primrec.unpair)
abbrev right := S.un (Primrec.snd.comp Primrec.unpair)

/-- Numerical expressions in two slots, with number parameters. -/
inductive Expr : (S.Num → S.Num → S.Num) → Prop where
  | first : Expr fun i _ => i
  | second : Expr fun _ j => j
  | param (a : S.Num) : Expr fun _ _ => a
  | next {p} : Expr p → Expr fun i j => S.succ (p i j)
  | unary {p} {f : ℕ → ℕ} (h : Primrec f) :
      Expr p → Expr fun i j => S.un h (p i j)
  | binary {p q} {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
      Expr p → Expr q → Expr fun i j => S.bin h (p i j) (q i j)

inductive Matrix : (S.Num → S.Num → Prop) → Prop where
  | eq {p q} : S.Expr p → S.Expr q → Matrix fun i j => p i j = q i j
  | mem {p} {X : Set S.Num} : S.Expr p → X ∈ S.sets → Matrix fun i j => p i j ∈ X
  | neg {p} : Matrix p → Matrix fun i j => ¬ p i j
  | both {p q} : Matrix p → Matrix q → Matrix fun i j => p i j ∧ q i j
  | either {p q} : Matrix p → Matrix q → Matrix fun i j => p i j ∨ q i j

/-- Only existential matrices in one numerical witness are required.
The comprehension rule requires a complementary existential definition. -/
structure Base : Prop where
  nonzero : ∀ a, S.succ a ≠ S.zero
  induction : ∀ {p}, S.Matrix p → (∃ w, p S.zero w) →
    (∀ i, (∃ w, p i w) → ∃ w, p (S.succ i) w) → ∀ i, ∃ w, p i w
  delta : ∀ {p q}, S.Matrix p → S.Matrix q →
    (∀ i, (∃ w, p i w) ↔ ¬ ∃ w, q i w) → {i | ∃ w, p i w} ∈ S.sets

def graph (f : S.Num → S.Num) : Set S.Num := {z | f (S.left z) = S.right z}

abbrev FunctionGraph := {f : S.Num → S.Num // S.graph f ∈ S.sets}

/-- The functional sort has no inhabitants. A real is a total, single-valued
graph belonging to the set sort, not a third sort of arbitrary functions. -/
def carrier : Carrier where
  Num := S.Num
  Real := S.FunctionGraph
  Functional := Empty
  read f := f.val
  answer u := nomatch u
  zero := S.zero
  succ := S.succ
  unary := S.un
  binary := S.bin

variable {S}

theorem Base.qf (h : S.Base) {P : S.Num → Prop}
    (p : S.Matrix fun i _ => P i) : {i | P i} ∈ S.sets := by
  have : Nonempty S.Num := ⟨S.zero⟩
  simpa using
    h.delta p p.neg (fun _ => by simp)

theorem Base.induce (h : S.Base) {P : S.Num → Prop}
    (p : S.Matrix fun i _ => P i) (b : P S.zero)
    (s : ∀ i, P i → P (S.succ i)) (i : S.Num) : P i :=
  (h.induction p ⟨S.zero,b⟩ (fun j hj => ⟨S.zero,s j hj.choose_spec⟩) i).choose_spec

end System

end Idempotent_Ultrafilters.Higher.Second
