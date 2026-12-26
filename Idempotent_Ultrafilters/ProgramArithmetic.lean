module

public import Idempotent_Ultrafilters.ProgramVector
public import Mathlib.Tactic.FinCases

/-! # Small numerical programs and their defining equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

variable {A : Type} {n : ℕ}

def v1 (a : A) : Fin 1 → A := Fin.cons a Fin.elim0
def v2 (a b : A) : Fin 2 → A := Fin.cons a (v1 b)
def v3 (a b c : A) : Fin 3 → A := Fin.cons a (v2 b c)

def at1 (p : PRCode 1) (a : PRCode n) := p.comp (v1 a)
def at2 (p : PRCode 2) (a b : PRCode n) := p.comp (v2 a b)
def at3 (p : PRCode 3) (a b c : PRCode n) := p.comp (v3 a b c)

def one : PRCode n := succ.at1 .zero
def pred : PRCode 1 := .prec .zero (.get 0)
def choose : PRCode 3 := .prec (.get 0) (.get 3)

/-- Recurse on the second operand to leave the first fixed. -/
def byRight (a : PRCode 1) (b : PRCode 3) : PRCode 2 :=
  (a.prec b).at2 (.get 1) (.get 0)

def add : PRCode 2 := byRight (.get 0) (succ.at1 (.get 1))
def sub : PRCode 2 := byRight (.get 0) (pred.at1 (.get 1))
def mul : PRCode 2 := byRight .zero (add.at2 (.get 1) (.get 2))

namespace Model

variable (M : Model A)

def unary (p : PRCode 1) (a : A) := M.run p (v1 a)
def binary (p : PRCode 2) (a b : A) := M.run p (v2 a b)
def ternary (p : PRCode 3) (a b c : A) := M.run p (v3 a b c)

@[simp] theorem run_at1 (p : PRCode 1) (a : PRCode n) (x : Fin n → A) :
    M.run (p.at1 a) x = M.unary p (M.run a x) := by
  unfold at1 unary
  rw [M.run_comp]
  apply congrArg (M.run p)
  funext i
  fin_cases i
  rfl

@[simp] theorem run_at2 (p : PRCode 2) (a b : PRCode n) (x : Fin n → A) :
    M.run (p.at2 a b) x = M.binary p (M.run a x) (M.run b x) := by
  unfold at2 binary
  rw [M.run_comp]
  apply congrArg (M.run p)
  funext i
  fin_cases i <;> rfl

@[simp] theorem run_at3 (p : PRCode 3) (a b c : PRCode n) (x : Fin n → A) :
    M.run (p.at3 a b c) x = M.ternary p (M.run a x) (M.run b x) (M.run c x) := by
  unfold at3 ternary
  rw [M.run_comp]
  apply congrArg (M.run p)
  funext i
  fin_cases i <;> rfl

def one := M.succ M.zero
def previous := M.unary pred
def branch := M.ternary choose
def plus := M.binary add
def minus := M.binary sub
def times := M.binary mul

@[simp] theorem unary_succ (a : A) : M.unary PRCode.succ a = M.succ a := M.run_succ _
@[simp] theorem run_one (x : Fin n → A) : M.run PRCode.one x = M.one := by
  rw [PRCode.one, M.run_at1, M.run_zero, M.unary_succ]; rfl

@[simp] theorem prev_zero : M.previous M.zero = M.zero :=
  (M.run_prec_zero .zero (.get 0) Fin.elim0).trans (M.run_zero _)

@[simp] theorem prev_succ (a : A) : M.previous (M.succ a) = a :=
  (M.run_prec_succ .zero (.get 0) a Fin.elim0).trans (M.run_get 0 _)

@[simp] theorem branch_zero (a b : A) : M.branch M.zero a b = a :=
  (M.run_prec_zero (.get 0) (.get 3) (v2 a b)).trans (M.run_get 0 _)

@[simp] theorem branch_succ (i a b : A) : M.branch (M.succ i) a b = b :=
  (M.run_prec_succ (.get 0) (.get 3) i (v2 a b)).trans (M.run_get 3 _)

theorem byRight_eq (a : PRCode 1) (b : PRCode 3) (x y : A) :
    M.binary (byRight a b) x y = M.binary (a.prec b) y x := by
  unfold binary byRight
  rw [M.run_at2, M.run_get, M.run_get]; rfl

theorem byRight_zero (a : PRCode 1) (b : PRCode 3) (x : A) :
    M.binary (byRight a b) x M.zero = M.unary a x :=
  (M.byRight_eq ..).trans (M.run_prec_zero a b (v1 x))

theorem byRight_succ (a : PRCode 1) (b : PRCode 3) (x y : A) :
    M.binary (byRight a b) x (M.succ y) =
      M.ternary b y (M.binary (byRight a b) x y) x := by
  rw [M.byRight_eq,M.byRight_eq]
  exact M.run_prec_succ a b y (v1 x)

@[simp] theorem plus_zero (x : A) : M.plus x M.zero = x :=
  (M.byRight_zero ..).trans (M.run_get 0 _)

@[simp] theorem plus_succ (x y : A) : M.plus x (M.succ y) = M.succ (M.plus x y) := by
  unfold plus add
  rw [M.byRight_succ, ternary, M.run_at1, M.run_get, M.unary_succ]; rfl

@[simp] theorem minus_zero (x : A) : M.minus x M.zero = x :=
  (M.byRight_zero ..).trans (M.run_get 0 _)

@[simp] theorem minus_succ (x y : A) : M.minus x (M.succ y) = M.previous (M.minus x y) := by
  unfold minus sub
  rw [M.byRight_succ, ternary, M.run_at1, M.run_get]; rfl

@[simp] theorem times_zero (x : A) : M.times x M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

@[simp] theorem times_succ (x y : A) : M.times x (M.succ y) = M.plus (M.times x y) x := by
  unfold times mul
  rw [M.byRight_succ, ternary, M.run_at2, M.run_get, M.run_get]; rfl

end Model

end Idempotent_Ultrafilters.Higher.PRCode
