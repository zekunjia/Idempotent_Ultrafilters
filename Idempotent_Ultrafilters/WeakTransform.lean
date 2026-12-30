module

public import Idempotent_Ultrafilters.WeakCompiler

/-! # Correctness of the compositional formula transformer -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)


variable [C.SyntaxLaws] {T : C.Real} {Y A : C.Num → Prop} {k : C.Num}

theorem move_eval (h : C.Clauses A T) (i g : ℕ) (p : PRCode 1)
    (s : names T (d.M.unary p k) Y) (z : C.Num) :
    C.satAt T (d.M.unary (d.move i g p) k) z ↔
      C.satAt T (C.numeral g) z ∧ Y (C.slot (i+1) z) := by
  let _ := d.numerals
  rw [move,both_eval,quant_eval,both_eval,num_eval,num_eval]
  simp only [h.quant,h.both,evalEq h,tvVar,slot_self,slot_other _ _ (show i+1 ≠ 0 by omega)]
  simp [s _,slot]

theorem call_eval (h : C.Clauses A T) (t : Truth.Term) (p : PRCode 1)
    (s : names T (d.M.unary p k) Y) :
    names T (d.M.unary (d.call t p) k) (fun z => Y (C.value t z)) := by
  let _ := d.numerals
  intro z
  rw [call,quant_eval,h.quant]
  simp only [move_eval d h 0 (graph t 0) p s,evalGraph h,slot_self,
    slot_other _ _ (show 0 ≠ 1 by decide)]
  simp [slot]

theorem bind_eval (h : C.Clauses A T) (p : PRCode 1)
    (s : names T (d.M.unary p k) Y) :
    names T (d.M.unary (d.bind p) k) (fun z => ∃ m, Y (C.pair z m)) := by
  let _ := d.numerals
  intro z
  rw [bind,quant_eval,quant_eval,h.quant]
  simp only [h.quant,move_eval d h 1 (pairing 0 1 2) p s,evalPair h,slot_self,
    slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
    slot_other _ _ (show 1 ≠ 2 by decide)]
  simp [slot]

theorem transform_eval (h : C.Clauses A T) (p : Truth.Expr) (s : names T k Y) :
    names T (d.M.unary (d.transform p) k) (C.run A Y p) := by
  let _ := d.numerals
  induction p with
  | eq a b | lt a b =>
    rw [transform,num_eval]
    intro z
    simp only [Scope.compare,evalQuant h,evalBoth h,evalGraph h,evalEq h,evalLess h,tvVar,
      slot_self,slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
      slot_other _ _ (show 1 ≠ 2 by decide)]
    simp [run,slot]
  | probe t =>
    rw [transform]
    apply call_eval d h t _ (Y := A)
    rw [num_eval]
    exact evalStart h
  | switched t =>
    rw [transform]
    apply call_eval d h t _ (Y := fun z => A z ↔ C.left z = C.zero)
    rw [num_eval]
    exact evalToggle h
  | prev t =>
    rw [transform]
    apply call_eval d h t _ (Y := Y)
    rw [PRCode.Model.unary,d.M.run_get]
    exact s
  | neg p ih =>
    rw [transform,join_eval,num_eval]
    intro z
    exact (h.neg _ z).trans (not_congr (ih z))
  | conj p q ih jh =>
    rw [transform,both_eval]
    intro z
    exact (h.both _ _ z).trans (and_congr (ih z) (jh z))
  | ex p ih => rw [transform]; exact d.bind_eval h _ ih
  | atArg t p ih => rw [transform]; exact d.call_eval h t _ ih

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
