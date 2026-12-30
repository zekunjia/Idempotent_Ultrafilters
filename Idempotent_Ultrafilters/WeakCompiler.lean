module

public import Idempotent_Ultrafilters.WeakNumerals
public import Idempotent_Ultrafilters.ArithmeticScopeCompile

/-! # An explicit first-order compiler over the recursion equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)


def numeral {n : ℕ} : ℕ → PRCode n
  | 0 => .zero
  | i+1 => PRCode.succ.at1 (numeral i)

theorem numeral_run {n : ℕ} (a : ℕ) (x : Fin n → C.Num) :
    d.M.run (numeral a) x = C.numeral a := by
  induction a with
  | zero => exact (d.M.run_zero _).trans d.implements.zero.symm
  | succ a ih =>
    rw [numeral,d.M.run_at1,d.M.unary_succ,ih,← d.implements.succ]
    rfl

noncomputable def join (p q : PRCode 1) := (d.V.twoCode Primrec₂.natPair).at2 p q

theorem join_eval (p q : PRCode 1) (x : C.Num) :
    d.M.unary (d.join p q) x = C.pair (d.M.unary p x) (d.M.unary q x) := by
  unfold join PRCode.Model.unary
  rw [d.M.run_at2,← d.implements.binary]
  rfl

theorem num_eval (n : ℕ) (x : C.Num) : d.M.unary (numeral n) x = C.numeral n :=
  d.numeral_run _ _

noncomputable def both (a b : PRCode 1) := d.join (numeral 4) (d.join a b)
noncomputable def quant (i : ℕ) (a : PRCode 1) :=
  d.join (numeral 5) (d.join (numeral i) a)

noncomputable def move (i g : ℕ) (p : PRCode 1) :=
  d.both (numeral g) (d.quant 0 (d.both (numeral (SatLang.eqn (SatLang.var 0)
    (SatLang.var (i+1)))) p))

noncomputable def call (t : Truth.Term) (p : PRCode 1) := d.quant 1 (d.move 0 (graph t 0) p)
noncomputable def bind (p : PRCode 1) := d.quant 1 (d.quant 2 (d.move 1 (pairing 0 1 2) p))

noncomputable def transform : Truth.Expr → PRCode 1
  | .eq a b => numeral (Scope.compare a b SatLang.eqn)
  | .lt a b => numeral (Scope.compare a b SatLang.less)
  | .probe t => d.call t (numeral start)
  | .switched t => d.call t (numeral toggle)
  | .prev t => d.call t (.get 0)
  | .neg p => d.join (numeral 3) (transform p)
  | .conj p q => d.both (transform p) (transform q)
  | .ex p => d.bind (transform p)
  | .atArg t p => d.call t (transform p)

theorem both_eval (a b : PRCode 1) (x : C.Num) :
    d.M.unary (d.both a b) x =
      C.pair (C.numeral 4) (C.pair (d.M.unary a x) (d.M.unary b x)) := by
  rw [both,join_eval,join_eval,num_eval]

theorem quant_eval (i : ℕ) (a : PRCode 1) (x : C.Num) :
    d.M.unary (d.quant i a) x =
      C.pair (C.numeral 5) (C.pair (C.numeral i) (d.M.unary a x)) := by
  rw [quant,join_eval,join_eval,num_eval,num_eval]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
