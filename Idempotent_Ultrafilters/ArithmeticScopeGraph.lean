module

public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.NumericalTableSat

/-!
# Standard formula numbers for the graphs of elementary arithmetic terms

A single code works for every oracle and every satisfaction class.  Slot zero
is the input; slot j + 1 is the output. All scratch slots are freshly bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

open Internal SatLang

def literal : ℕ → ℕ
  | 0 => SatLang.zero
  | n+1 => SatLang.succ (literal n)

def pairing (i j k : ℕ) : ℕ :=
  let a := var i
  let b := var j
  let d := var k
  both (neg (both (less a b) (neg (eqn (add (mul b b) a) d))))
    (neg (both (neg (less a b)) (neg (eqn (add (add (mul a a) a) b) d))))

def graph : Internal.Truth.Term → ℕ → ℕ
  | .arg, j => eqn (var 0) (var (j+1))
  | .num n, j => eqn (literal n) (var (j+1))
  | .add a b, j => quant (j+2) (quant (j+3) (both (graph a (j+1)) (both (graph b (j+2))
      (eqn (add (var (j+2)) (var (j+3))) (var (j+1))))))
  | .mul a b, j => quant (j+2) (quant (j+3) (both (graph a (j+1)) (both (graph b (j+2))
      (eqn (mul (var (j+2)) (var (j+3))) (var (j+1))))))
  | .pair a b, j => quant (j+2) (quant (j+3) (both (graph a (j+1)) (both (graph b (j+2))
      (pairing (j+2) (j+3) (j+1)))))
  | .left a, j => quant (j+2) (quant (j+3) (both (graph a (j+1))
      (pairing (j+1) (j+3) (j+2))))
  | .right a, j => quant (j+2) (quant (j+3) (both (graph a (j+1))
      (pairing (j+3) (j+1) (j+2))))

class ExactNumerals {indexed : Bool} (C : Frame indexed) : Prop where
  unary : ∀ {f : ℕ → ℕ} (p : Primrec f) (n : ℕ), C.unary p (C.numeral n) = C.numeral (f n)
  binary : ∀ {f : ℕ → ℕ → ℕ} (p : Primrec₂ f) (m n : ℕ),
    C.binary p (C.numeral m) (C.numeral n) = C.numeral (f m n)

instance (C : Frame) : ExactNumerals C where
  unary := C.unary_numeral
  binary := C.binary_numeral

variable {indexed : Bool} {C : Frame indexed} [C.SyntaxLaws] [ExactNumerals C] {A : C.Num → Prop} {T : C.Real}

theorem tvLit (C : Frame indexed) [C.SyntaxLaws] [ExactNumerals C] (s : C.Num) (n : ℕ) :
    C.tv s (C.numeral (literal n)) = C.numeral n := by
  induction n with
  | zero => exact C.tv_zero s
  | succ i ih =>
    rw [literal, ← ExactNumerals.unary (C := C) succ_pr, C.tv_succ, ih]; rfl

theorem tvVar (C : Frame indexed) [C.SyntaxLaws] [ExactNumerals C] (s : C.Num) (i : ℕ) :
    C.tv s (C.numeral (var i)) = C.slot i s := by
  rw [← ExactNumerals.unary (C := C) var_pr, C.tv_var]; rfl

theorem tvAdd (C : Frame indexed) [C.SyntaxLaws] [ExactNumerals C] (s : C.Num) (t u : ℕ) :
    C.tv s (C.numeral (add t u)) = C.binary Primrec.nat_add
      (C.tv s (C.numeral t)) (C.tv s (C.numeral u)) := by
  rw [← ExactNumerals.binary (C := C) add_pr, C.tv_add]

theorem tvMul (C : Frame indexed) [C.SyntaxLaws] [ExactNumerals C] (s : C.Num) (t u : ℕ) :
    C.tv s (C.numeral (mul t u)) = C.binary Primrec.nat_mul
      (C.tv s (C.numeral t)) (C.tv s (C.numeral u)) := by
  rw [← ExactNumerals.binary (C := C) mul_pr, C.tv_mul]

theorem pairNum (C : Frame indexed) [C.SyntaxLaws] [ExactNumerals C] (i j : ℕ) :
    C.numeral (Nat.pair i j) = C.pair (C.numeral i) (C.numeral j) :=
  (ExactNumerals.binary (C := C) Primrec₂.natPair i j).symm

theorem evalEq (h : C.Clauses A T) (s : C.Num) (t u : ℕ) :
    C.satAt T (C.numeral (eqn t u)) s ↔ C.tv s (C.numeral t) = C.tv s (C.numeral u) := by
  rw [eqn, pairNum, pairNum, h.eqn]

theorem evalLess (h : C.Clauses A T) (s : C.Num) (t u : ℕ) :
    C.satAt T (C.numeral (less t u)) s ↔ C.LT (C.tv s (C.numeral t))
      (C.tv s (C.numeral u)) := by
  rw [less, pairNum, pairNum, h.less]

theorem evalBoth (h : C.Clauses A T) (s : C.Num) (p q : ℕ) :
    C.satAt T (C.numeral (both p q)) s ↔ C.satAt T (C.numeral p) s ∧
      C.satAt T (C.numeral q) s := by
  rw [both, pairNum, pairNum, h.both]

theorem evalNeg (h : C.Clauses A T) (s : C.Num) (p : ℕ) :
    C.satAt T (C.numeral (neg p)) s ↔ ¬ C.satAt T (C.numeral p) s := by
  rw [neg, pairNum, h.neg]

theorem evalQuant (h : C.Clauses A T) (s : C.Num) (i p : ℕ) :
    C.satAt T (C.numeral (quant i p)) s ↔ ∃ m, C.satAt T (C.numeral p)
      (C.put s (C.numeral i) m) := by
  rw [quant, pairNum, pairNum, h.quant]

theorem evalPair (h : C.Clauses A T) (s : C.Num) (i j k : ℕ) :
    C.satAt T (C.numeral (pairing i j k)) s ↔ C.pair (C.slot i s) (C.slot j s) = C.slot k s := by
  simp only [pairing,evalBoth h,evalNeg h,evalLess h,evalEq h,tvAdd,tvMul,tvVar]
  cases indexed with
  | false => exact C.syntaxRules.pairGraph (C.slot i s) (C.slot j s) (C.slot k s) C.zero
  | true =>
    exact RelFormula.transfer3 Tables.pairGraphTest
      (fun a b c => Tables.standard_syntaxTests Tables.pairGraphTest
        (by simp [Tables.syntaxTests]) a b c 0) C (C.slot i s) (C.slot j s) (C.slot k s)

theorem evalGraph (h : C.Clauses A T) (t : Internal.Truth.Term) (j : ℕ) (s : C.Num) :
    C.satAt T (C.numeral (graph t j)) s ↔ C.value t (C.slot 0 s) = C.slot (j+1) s := by
  have d (i : ℕ) : 0 ≠ i+1 := by omega
  have e (i : ℕ) : i+1 ≠ i+2 := by omega
  have f (i : ℕ) : i+1 ≠ i+3 := by omega
  induction t generalizing j s with
  | arg => simp only [graph,evalEq h,tvVar,value_arg]
  | num n => simp only [graph,evalEq h,tvVar,tvLit,value_num]
  | add a b ih jh | mul a b ih jh | pair a b ih jh =>
    simp only [graph,evalQuant h,evalBoth h,ih,jh,evalPair h,evalEq h,tvAdd,tvMul,tvVar,
      value_add,value_mul,value_pair,slot_self,slot_other _ _ (d (j+2)),
      slot_other _ _ (d (j+1)),slot_other _ _ (e (j+1)),slot_other _ _ (e j),
      slot_other _ _ (f j)]
    simp
  | left a ih | right a ih =>
    simp only [graph,evalQuant h,evalBoth h,ih,evalPair h,slot_self,
      slot_other _ _ (d (j+2)),slot_other _ _ (d (j+1)),slot_other _ _ (e (j+1)),
      slot_other _ _ (e j),slot_other _ _ (f j),value_left,value_right]
    constructor
    · rintro ⟨_,_,rfl,m⟩
      rw [← m]
      simp
    · intro v
      first
      | exact ⟨_,C.right (C.value a (C.slot 0 s)),rfl,by rw [← v,pair_left_right]⟩
      | exact ⟨_,C.left (C.value a (C.slot 0 s)),rfl,by rw [← v,pair_left_right]⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
