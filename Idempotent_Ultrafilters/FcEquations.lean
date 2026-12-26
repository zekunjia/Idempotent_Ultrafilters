module

public import Idempotent_Ultrafilters.FcSyntax
public import Idempotent_Ultrafilters.LambdaPrimComplete

/-!
# Arithmetic equations and the typed combinator rules

An arithmetic instance requires a derivation from primitive defining
equations after packing the arguments of each fully applied symbol
into a fixed right-associated tuple. Numerical variables can then be
replaced by arbitrary terms. Symbols are indexed extensionally by
primitive recursive functions, not by intensional program codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty

variable {Γ : Ctx} {t : Ty}

namespace Term

def atNum (f : Term Γ R) (n : Term Γ N) := app 0 N f n
def atFun (u : Term Γ F) (x : Term Γ R) := app 1 N u x

def two (f : Term Γ (low 2)) (i y : Term Γ N) := (app 0 R f i).atNum y

def succ (n : Term Γ N) := (prim 0 Nat.succ Primrec.succ).atNum n

def iter (x : Term Γ N) (b : Term Γ (low 2)) (n : Term Γ N) :=
  (app 2 R (app 0 (arr 2 R) recursor x) b).atNum n

def constant {r : ℕ} (s : ℕ) (a : Term Γ (low r)) :=
  app r (arr s (low r)) (K r s) a

def dist {k : ℕ} (f : Term Γ (low (k+2))) (g : Term Γ R) :=
  app 1 (low (k+1)) (app (k+2) (arr 1 (low (k+1))) (S k) f) g

theorem eval_num (f : Term Γ R) (n : Term Γ N) (e : Env Γ) :
    (f.atNum n).eval e = (f.eval e).val (n.eval e) := rfl

theorem eval_fun (u : Term Γ F) (x : Term Γ R) (e : Env Γ) :
    (u.atFun x).eval e = u.eval e (x.eval e) := rfl

end Term

inductive Pure : ℕ → Type where
  | var (i : ℕ) : Pure 0
  | num (a : ℕ) : Pure 0
  | prim (k : ℕ) (f : Args k → ℕ) (hf : Primrec f) : Pure (k+1)
  | app (k : ℕ) (f : Pure (k+1)) (a : Pure 0) : Pure k

def Pure.fill (x : ℕ → Term Γ N) : {k : ℕ} → Pure k → Term Γ (low k)
  | _, .var i => x i
  | _, .num a => .num a
  | _, .prim k f h => .prim k f h
  | _, .app k f a => .app 0 (low k) (f.fill x) (a.fill x)

def Pure.val (x : ℕ → ℕ) : {k : ℕ} → Pure k → Low k
  | _, .var i => x i
  | _, .num a => a
  | _, .prim _ f h => ⟨f,h.to_comp⟩
  | _, .app k f a => applyLow k (f.val x) (a.val x)

theorem Pure.eval {k : ℕ} (p : Pure k) (x : ℕ → Term Γ N) (e : Env Γ) :
    (p.fill x).eval e = p.val (fun i => (x i).eval e) := by
  induction p with
  | app k f a ih jh =>
    change applyLow k ((f.fill x).eval e) ((a.fill x).eval e) = _
    rw [ih,jh]
    rfl
  | _ => rfl

namespace Pure

/-- The final argument is a number, not a pair with an extra terminator. -/
def unpack : (k : ℕ) → ℕ → Args k
  | 0, n => n
  | k+1, n => (n.unpair.1, unpack k n.unpair.2)

theorem unpack_pr (k : ℕ) : Primrec (unpack k) := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih =>
    exact (Primrec.fst.comp Primrec.unpair).pair (ih.comp (Primrec.snd.comp Primrec.unpair))

theorem unpack_pair (k a b : ℕ) : unpack (k+1) (Nat.pair a b) = (a, unpack k b) := by
  rw [unpack, Nat.unpair_pair]

/-- Prepend a numerical argument to the tuple of the remaining arguments. -/
def prepend : ℕ → Lambda.Pure → Lambda.Pure → Lambda.Pure
  | 0, a, _ => a
  | _+1, a, t => a.pair t

/-- Traverse an application spine, accumulating its pending arguments.
The primitive symbol at the head reads the resulting numerical tuple. -/
def lowerAux : {k : ℕ} → Pure k → Lambda.Pure → Lambda.Pure
  | _, .var i, _ => .var i
  | _, .num n, _ => .num n
  | _, .prim k _ h, t => .prim (h.comp (unpack_pr k)) t
  | _, .app k f a, t => f.lowerAux (prepend k (a.lowerAux .zero) t)

def lower (p : Pure 0) : Lambda.Pure := p.lowerAux .zero

private def applyTuple : (k : ℕ) → Low k → ℕ → ℕ
  | 0, n, _ => n
  | k+1, f, t => f.val (unpack k t)

private theorem lowerAux_val {k : ℕ} (p : Pure k) (x : ℕ → ℕ) (t : Lambda.Pure) :
    (p.lowerAux t).val x = applyTuple k (p.val x) (t.val x) := by
  induction p generalizing t with
  | var | prim => rfl
  | num n => exact Lambda.Pure.val_num x n
  | app k f a ih jh =>
    rw [lowerAux, ih]
    have e : (a.lowerAux .zero).val x = a.val x := jh _
    cases k with
    | zero =>
      rw [prepend, e]
      rfl
    | succ k =>
      rw [prepend, Lambda.Pure.val_pair, e]
      exact congrArg (f.val x).val (unpack_pair k (a.val x) (t.val x))

theorem lower_val (p : Pure 0) (x : ℕ → ℕ) : p.lower.val x = p.val x :=
  lowerAux_val p x .zero

/-- Admissibility uses extensional equality to identify primitive symbols;
it is not a constructor of the calculus. -/
theorem derive {p q : Pure 0} (h : ∀ x, p.val x = q.val x) :
    Lambda.PrimEquation p.lower q.lower :=
  Lambda.PrimEquation.complete fun x => (lower_val p x).trans ((h x).trans (lower_val q x).symm)

end Pure

open Term

/-- The small rule set has numeral expansion and the two primitive
recursions for the zero-test and the gate. All other indexed numerical
constants have no defining equations in this setting. -/
inductive ArithmeticRules where
  | elementary
  | indexed

def gateValue (p : ℕ × ℕ) : ℕ := if p.1 = 0 then 0 else p.2

theorem gate_primitive : Primrec gateValue :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 0) Primrec.snd

def gate : Term Γ (low 2) := .prim 1 gateValue gate_primitive

def complementBit : Term Γ R := .prim 0 (fun i : ℕ => 1 - i)
  (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)

inductive Equation (Γ : Ctx) : {t : Ty} → Term Γ t → Term Γ t → optParam ArithmeticRules .indexed → Prop where
  | arithmetic (p q : Pure 0) (h : Lambda.PrimEquation p.lower q.lower) (s : ℕ → Term Γ N) :
      Equation Γ (p.fill s) (q.fill s)
  | numeral {rules : ArithmeticRules} (i : ℕ) : Equation Γ (succ (.num i)) (.num (i+1)) rules
  | gateZero {rules : ArithmeticRules} (b : Term Γ N) : Equation Γ (gate.two (.num 0) b) (.num 0) rules
  | gateStep {rules : ArithmeticRules} (a b : Term Γ N) : Equation Γ (gate.two a.succ b) b rules
  | bitZero {rules : ArithmeticRules} : Equation Γ (complementBit.atNum (.num 0)) (.num 1) rules
  | bitStep {rules : ArithmeticRules} (a : Term Γ N) : Equation Γ (complementBit.atNum a.succ) (.num 0) rules
  | recZero {rules : ArithmeticRules} (x : Term Γ N) (b : Term Γ (low 2)) : Equation Γ (iter x b (.num 0)) x rules
  | recStep {rules : ArithmeticRules} (x : Term Γ N) (b : Term Γ (low 2)) (n : Term Γ N) :
      Equation Γ (iter x b n.succ) (b.two n (iter x b n)) rules
  | const {rules : ArithmeticRules} {r s : ℕ} (x : Term Γ (low r)) (y : Term Γ (low s)) :
      Equation Γ (app s (low r) (constant s x) y) x rules
  | distribute {rules : ArithmeticRules} {k : ℕ} (f : Term Γ (low (k+2))) (g : Term Γ R) (n : Term Γ N) :
      Equation Γ (app 0 (low k) (dist f g) n)
        (app 0 (low k) (app 0 (low (k+1)) f n) (g.atNum n)) rules

theorem Equation.allow {rules : ArithmeticRules} {x y : Term Γ t} (h : Equation Γ x y rules) :
    Equation Γ x y := by
  cases h <;> constructor
  assumption

theorem Equation.sound {rules : ArithmeticRules} {x y : Term Γ t} (h : Equation Γ x y rules) (e : Env Γ) :
    x.eval e = y.eval e := by
  cases h with
  | arithmetic p q h s =>
    let x : ℕ → ℕ := fun i => (s i).eval e
    exact (p.eval s e).trans (((p.lower_val x).symm.trans
      ((h.sound x).trans (q.lower_val x))).trans (q.eval s e).symm)
  | numeral | gateZero | gateStep | bitZero | recZero | recStep => rfl
  | bitStep a => exact Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le (a.eval e)))
  | const x y => exact const_eq _ _ (x.eval e) (y.eval e)
  | distribute f g n => exact distribute_eq _ (f.eval e) (g.eval e) (n.eval e)

end Idempotent_Ultrafilters.Higher.Fc
