module

public import Idempotent_Ultrafilters.ArithmeticScopeGraph

/-!
# Oracle-independent primitive recursive substitution into satisfaction codes

A single numerical transformer compiles a fixed expression around any
previous code, including at nonstandard inputs. It does not inspect the
satisfaction table, the input predicate, or the interpretation of the oracle.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

open Internal SatLang

def start := pred (var 0)

def toggle : ℕ :=
  let b := quant 1 (both (graph (.left .arg) 0) (eqn (var 1) SatLang.zero))
  both (neg (both start (neg b))) (neg (both b (neg start)))

def invoke (t : Internal.Truth.Term) (k : ℕ) : ℕ :=
  quant 1 (both (graph t 0) (quant 0 (both (eqn (var 0) (var 1)) k)))

def quantify (k : ℕ) : ℕ :=
  quant 1 (quant 2 (both (pairing 0 1 2) (quant 0 (both (eqn (var 0) (var 2)) k))))

def compare (a b : Internal.Truth.Term) (test : ℕ → ℕ → ℕ) : ℕ :=
  quant 1 (quant 2 (both (graph a 0) (both (graph b 1) (test (var 1) (var 2)))))

def transform : Internal.Truth.Expr → ℕ → ℕ
  | .eq a b, _ => compare a b eqn
  | .lt a b, _ => compare a b less
  | .probe t, _ => invoke t start
  | .switched t, _ => invoke t toggle
  | .prev t, k => invoke t k
  | .neg p, k => neg (transform p k)
  | .conj p q, k => both (transform p k) (transform q k)
  | .ex p, k => quantify (transform p k)
  | .atArg t p, k => invoke t (transform p k)

theorem invoke_pr (t : Internal.Truth.Term) : Primrec (invoke t) :=
  quant_pr.comp (Primrec.const _) (both_pr.comp (Primrec.const _)
    (quant_pr.comp (Primrec.const _) (both_pr.comp (Primrec.const _) Primrec.id)))

theorem quantify_pr : Primrec quantify :=
  quant_pr.comp (Primrec.const _) (quant_pr.comp (Primrec.const _)
    (both_pr.comp (Primrec.const _)
      (quant_pr.comp (Primrec.const _) (both_pr.comp (Primrec.const _) Primrec.id))))

theorem transform_pr (p : Internal.Truth.Expr) : Primrec (transform p) := by
  induction p with
  | eq a b => exact Primrec.const (compare a b eqn)
  | lt a b => exact Primrec.const (compare a b less)
  | probe t => exact Primrec.const (invoke t start)
  | switched t => exact Primrec.const (invoke t toggle)
  | prev t => exact invoke_pr t
  | neg _ ih => exact neg_pr.comp ih
  | conj _ _ ih jh => exact both_pr.comp ih jh
  | ex _ ih => exact quantify_pr.comp ih
  | atArg t _ ih => exact (invoke_pr t).comp ih

section

variable {indexed : Bool} {C : Frame indexed} [C.SyntaxLaws] [ExactNumerals C] {A Y : C.Num → Prop} {T : C.Real} {k : C.Num}

theorem evalStart (h : C.Clauses A T) : names T (C.numeral start) A := by
  rw [start,pred,pairNum,← ExactNumerals.unary (C := C) var_pr]
  exact h.initial

theorem evalToggle (h : C.Clauses A T) :
    names T (C.numeral toggle) (fun z => A z ↔ C.left z = C.zero) := by
  intro s
  simp only [toggle,evalBoth h,evalNeg h,evalQuant h,evalGraph h,evalEq h,tvVar,
    C.tv_zero,evalStart h s,value_left,value_arg,slot_self,slot_other _ _ (show 0 ≠ 1 by decide)]
  simp [slot]
  tauto

end

variable {C : Frame} {A Y : C.Num → Prop} {T : C.Real} {k : C.Num}

theorem eval2 {f g : ℕ → ℕ} (a : Primrec f) (b : Primrec g) (j : ℕ) (x : C.Num) :
    C.unary (Primrec₂.natPair.comp (Primrec.const j) (Primrec₂.natPair.comp a b)) x =
      C.pair (C.numeral j) (C.pair (C.unary a x) (C.unary b x)) := by
  rw [C.binary_comp Primrec₂.natPair (Primrec.const j) (Primrec₂.natPair.comp a b),unary_const,
    C.binary_comp Primrec₂.natPair a b]; rfl

theorem putBoth {f g : ℕ → ℕ} (a : Primrec f) (b : Primrec g) (x : C.Num) :
    C.unary (both_pr.comp a b) x =
      C.pair (C.numeral 4) (C.pair (C.unary a x) (C.unary b x)) :=
  eval2 a b _ x

theorem putQuant {f : ℕ → ℕ} (i : ℕ) (a : Primrec f) (x : C.Num) :
    C.unary (quant_pr.comp (Primrec.const i) a) x =
      C.pair (C.numeral 5) (C.pair (C.numeral i) (C.unary a x)) := by
  have e := eval2 (Primrec.const i) a 5 x
  rw [unary_const] at e
  exact e

theorem move_eval (h : C.Clauses A T) (i g : ℕ) (d : names T k Y)
    (s : C.Num) :
    C.satAt T (C.unary (both_pr.comp (Primrec.const g)
      (quant_pr.comp (Primrec.const 0)
        (both_pr.comp (Primrec.const (eqn (var 0) (var (i+1)))) Primrec.id))) k) s ↔
    C.satAt T (C.numeral g) s ∧ Y (C.slot (i+1) s) := by
  let q := Primrec.const (α := ℕ) (eqn (var 0) (var (i+1)))
  let u := both_pr.comp q Primrec.id
  rw [putBoth (Primrec.const g) (quant_pr.comp (Primrec.const 0) u),
    putQuant 0 u,putBoth q Primrec.id,unary_id,unary_const,unary_const]
  simp only [h.quant,h.both,evalEq h,tvVar,slot_self,slot_other _ _ (show i+1 ≠ 0 by omega)]
  simp [d _,slot]

theorem invoke_eval (h : C.Clauses A T) (t : Internal.Truth.Term) (d : names T k Y) :
    names T (C.unary (invoke_pr t) k) (fun z => Y (C.value t z)) := by
  intro s
  let b := both_pr.comp (Primrec.const (α := ℕ) (graph t 0)) (quant_pr.comp (Primrec.const 0)
    (both_pr.comp (Primrec.const (eqn (var 0) (var 1))) Primrec.id))
  rw [show C.unary (invoke_pr t) k = _ from putQuant 1 b k, h.quant]
  simp only [move_eval h 0 (graph t 0) d,evalGraph h,slot_self,
    slot_other _ _ (show 0 ≠ 1 by decide)]
  simp [slot]

theorem quantify_eval (h : C.Clauses A T) (d : names T k Y) :
    names T (C.unary quantify_pr k) (fun z => ∃ m, Y (C.pair z m)) := by
  intro s
  let b := both_pr.comp (Primrec.const (α := ℕ) (pairing 0 1 2)) (quant_pr.comp (Primrec.const 0)
    (both_pr.comp (Primrec.const (eqn (var 0) (var 2))) Primrec.id))
  rw [show C.unary quantify_pr k = _ from putQuant 1 (quant_pr.comp (Primrec.const 2) b) k,
    putQuant 2 b,h.quant]
  simp only [h.quant,move_eval h 1 (pairing 0 1 2) d,evalPair h,slot_self,
    slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
    slot_other _ _ (show 1 ≠ 2 by decide)]
  simp [slot]

theorem transform_eval (h : C.Clauses A T) (p : Internal.Truth.Expr) (d : names T k Y) :
    names T (C.unary (transform_pr p) k) (C.run A Y p) := by
  induction p with
  | eq a b =>
    rw [show C.unary (transform_pr (.eq a b)) k = _ from C.unary_const (compare a b eqn) k]
    intro s
    simp only [compare,evalQuant h,evalBoth h,evalGraph h,evalEq h,tvVar,slot_self,
      slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
      slot_other _ _ (show 1 ≠ 2 by decide)]
    simp [run,slot]
  | lt a b =>
    rw [show C.unary (transform_pr (.lt a b)) k = _ from C.unary_const (compare a b less) k]
    intro s
    simp only [compare,evalQuant h,evalBoth h,evalGraph h,evalLess h,tvVar,slot_self,
      slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
      slot_other _ _ (show 1 ≠ 2 by decide)]
    simp [run,slot]
  | probe t =>
    rw [show C.unary (transform_pr (.probe t)) k = _ from C.unary_const (invoke t start) k,
      ← C.unary_numeral (invoke_pr t)]
    exact invoke_eval h t (evalStart h)
  | switched t =>
    rw [show C.unary (transform_pr (.switched t)) k = _ from C.unary_const (invoke t toggle) k,
      ← C.unary_numeral (invoke_pr t)]
    exact invoke_eval h t (evalToggle h)
  | prev t => exact invoke_eval h t d
  | neg p ih =>
    rw [show C.unary (transform_pr (.neg p)) k = _ from
      C.binary_comp Primrec₂.natPair (Primrec.const 3) (transform_pr p) k,unary_const]
    intro s
    exact (h.neg _ s).trans (not_congr (ih s))
  | conj p q ih jh =>
    rw [show C.unary (transform_pr (.conj p q)) k = _ from putBoth (transform_pr p)
      (transform_pr q) k]
    intro s
    exact (h.both _ _ s).trans (and_congr (ih s) (jh s))
  | ex p ih =>
    rw [show C.unary (transform_pr (.ex p)) k = _ from
      C.unary_comp quantify_pr (transform_pr p) k]
    exact quantify_eval h ih
  | atArg t p ih =>
    rw [show C.unary (transform_pr (.atArg t p)) k = _ from
      C.unary_comp (invoke_pr t) (transform_pr p) k]
    exact invoke_eval h t ih

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
