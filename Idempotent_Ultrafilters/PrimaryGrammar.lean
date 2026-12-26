module

public import Idempotent_Ultrafilters.PrimaryGrammarEmit

/-!
# Finite parameter packing for numerical terms and primary formulas

Every declaration in a formula sees the same tuple of oracle parameters.
The compiled formula uses only one stream, with the tuple indexed by
columns. A query coordinate and a quantified variable each occupy a new
head slot. Neither translation adds quantifiers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Grammar

variable {r n : ℕ} {k : Kind}

def pack (B : Parameters r) : Stream := fun i =>
  if h : i.unpair.1 < r then B ⟨i.unpair.1,h⟩ i.unpair.2 else 0

theorem pack_pair (B : Parameters r) (i : Fin r) (j : ℕ) :
    pack B (Nat.pair i.val j) = B i j := by
  simp [pack,Nat.unpair_pair,i.isLt]

def numeral : ℕ → Term
  | 0 => .zero
  | i+1 => .succ (numeral i)

theorem numeral_eval (i : ℕ) (X C : Stream) (w : List ℕ) :
    (numeral i).baire X C w = i := by
  induction i with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ h

def columns : Reader r := fun i t => .param (.pair (numeral i.val) t)

theorem read_columns (B : Parameters r) (X : Stream) (i : Fin r) (t : Term) (w : List ℕ) :
    (columns i t).baire X (pack B) w = B i (t.baire X (pack B) w) := by
  rw [columns,Term.baire,Term.baire,numeral_eval,pack_pair]

theorem Tree.columns_eval (t : Tree r k n) (X : Stream) (B : Parameters r) (v : Fin n → ℕ) :
    (t.inline columns).baire X (pack B) (List.ofFn v) = t.eval X B v :=
  t.inline_eval columns X (pack B) B (read_columns B X) v

theorem Relative.compress {f : Operation r n} (h : Relative r f) :
    ∃ t : Term, ∀ X B v, t.baire X (pack B) (List.ofFn v) = f X B v := by
  obtain ⟨s,rfl⟩ := h.symbol
  exact ⟨_,s.columns_eval⟩

inductive Statement (r : ℕ) : ℕ → Type
  | equal {n : ℕ} (a b : Expr r n) : Statement r n
  | ask {n : ℕ} (t : Expr r (n+1)) : Statement r n
  | neg {n : ℕ} (p : Statement r n) : Statement r n
  | conj {n : ℕ} (p q : Statement r n) : Statement r n
  | ex {n : ℕ} (p : Statement r (n+1)) : Statement r n

namespace Statement

def eval : {n : ℕ} → Statement r n → Ultrafilter ℕ → Stream → Parameters r →
    (Fin n → ℕ) → Prop
  | _, .equal a b, _, X, B, v => a.eval X B v = b.eval X B v
  | _, .ask t, U, X, B, v => {i | t.eval X B (Fin.cons i v) = 0} ∈ U
  | _, .neg p, U, X, B, v => ¬ p.eval U X B v
  | _, .conj p q, U, X, B, v => p.eval U X B v ∧ q.eval U X B v
  | _, .ex p, U, X, B, v => ∃ i, p.eval U X B (Fin.cons i v)

def quantifiers : {n : ℕ} → Statement r n → List Bool
  | _, .equal _ _ | _, .ask _ => []
  | _, .neg p => p.quantifiers.map Bool.not
  | _, .conj p q => p.quantifiers ++ q.quantifiers
  | _, .ex p => false :: p.quantifiers

def inline (c : Reader r) : {n : ℕ} → Statement r n → Formula
  | _, .equal a b => .equal (a.inline c) (b.inline c)
  | _, .ask t => .ask (t.inline c)
  | _, .neg p => .neg (p.inline c)
  | _, .conj p q => .conj (p.inline c) (q.inline c)
  | _, .ex p => .ex (p.inline c)

theorem inline_quantifiers (p : Statement r n) (c : Reader r) :
    (p.inline c).quantifiers = p.quantifiers := by
  induction p <;> simp only [inline,Formula.quantifiers,quantifiers, *]

theorem inline_eval (p : Statement r n) (c : Reader r)
    (U : Ultrafilter ℕ) (X C : Stream) (B : Parameters r)
    (read : ∀ j t v, (c j t).baire X C v = B j (t.baire X C v))
    (v : Fin n → ℕ) :
    (p.inline c).baire U X C (List.ofFn v) ↔ p.eval U X B v := by
  induction p with
  | equal a b =>
    rw [inline,Formula.baire,eval,a.inline_eval c X C B read,b.inline_eval c X C B read]
  | ask t =>
    rw [inline,Formula.baire,eval]
    have e (i : ℕ) := t.inline_eval c X C B read (Fin.cons i v)
    simp only [List.ofFn_cons] at e
    simp only [e]
  | neg _ h => exact not_congr (h v)
  | conj _ _ h e => exact and_congr (h v) (e v)
  | ex _ h =>
    rw [inline,Formula.baire,eval]
    exact exists_congr fun i => by simpa only [List.ofFn_cons] using h (Fin.cons i v)

theorem compress (p : Statement r n) :
    ∃ q : Formula, q.quantifiers = p.quantifiers ∧
      ∀ U X B v, q.baire U X (pack B) (List.ofFn v) ↔ p.eval U X B v :=
  ⟨p.inline columns,p.inline_quantifiers _,fun U X B =>
    p.inline_eval columns U X (pack B) B (read_columns B X)⟩

def declare (n : ℕ) : Formula → Statement 1 n
  | .equal a b => .equal (expand n a) (expand n b)
  | .ask t => .ask (expand (n+1) t)
  | .neg p => .neg (declare n p)
  | .conj p q => .conj (declare n p) (declare n q)
  | .ex p => .ex (declare (n+1) p)

theorem declare_quantifiers (p : Formula) (n : ℕ) :
    (declare n p).quantifiers = p.quantifiers := by
  induction p generalizing n <;> simp only [declare,Formula.quantifiers,quantifiers, *]

theorem declare_eval (p : Formula) (U : Ultrafilter ℕ) (X : Stream)
    (B : Parameters 1) (v : Fin n → ℕ) :
    (declare n p).eval U X B v ↔ p.baire U X (B 0) (List.ofFn v) := by
  induction p generalizing n with
  | equal a b | ask a =>
    simp only [declare,eval,Formula.baire,expand_eval,List.ofFn_cons]
  | neg _ h => exact not_congr (h v)
  | conj _ _ h e => exact and_congr (h v) (e v)
  | ex _ h =>
    rw [declare,Formula.baire,eval]
    exact exists_congr fun i => by simpa only [List.ofFn_cons] using h (Fin.cons i v)

end Statement

end Idempotent_Ultrafilters.Primary.Grammar
