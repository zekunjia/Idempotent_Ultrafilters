module

public import Idempotent_Ultrafilters.FcFiniteTestsCore
public import Idempotent_Ultrafilters.LambdaPureLift
public import Idempotent_Ultrafilters.LambdaValueOps

/-! # Closing numerical tests in the typed lambda calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest

def lambdaVars : ℕ → Term [N,N,N,N] N :=
  args .zero (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))
    (.var (.succ .zero)) (.var .zero)

def lambdaEq (p q : Pure) : Form [N,N,N,N] :=
  .eq (p.fill lambdaVars) (q.fill lambdaVars)

def lambdaForm (p : FiniteTest) : Form [] :=
  .all N (.all N (.all N (.all N (matrix lambdaEq .bot .imp .and p))))

theorem standard_lambda (p : FiniteTest) : (lambdaForm p).holds () ↔ Standard p := by
  simp only [lambdaForm,Form.holds,Standard]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let e : ctx [N,N,N,N] := (((((),a),b),c),d)
  refine Iff.trans ?_ (withValues_val _ _)
  apply matrix_correct (fun v : Form [N,N,N,N] => v.holds e)
  · intro s t
    simp only [lambdaEq,Form.holds,Pure.eval,lambdaVars]
    erw [args_map (fun u : Term [N,N,N,N] N => u.interp e)]
    rfl
  · exact id
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ => Iff.rfl

theorem val_fill {rules : ArithmeticRules} (C : Chain rules) {Γ : Ctx}
    (e : Assignment C.tower Γ) (v : ℕ → Term Γ N) (p : Pure) :
    C.val e (p.fill v) = C.frameCarrier.calc (fun i => C.val e (v i)) p := by
  induction p with
  | var | zero => rfl
  | succ p ih => exact (Chain.val_succ _).trans (congrArg C.succ ih)
  | prim h _ ih => exact congrArg (C.unary h) ih
  | bin h _ _ ih jh => exact congrArg₂ (C.binary h) ih jh

theorem holds_lambda {rules : ArithmeticRules} (C : Chain rules) (p : FiniteTest) :
    C.Holds C.emptyAssignment (lambdaForm p) ↔ Valid C.frameCarrier p := by
  rw [valid_lift (C := C.frameCarrier) (embed_surjective C N)]
  simp only [lambdaForm,Chain.holds_all]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let e : Assignment C.tower [N,N,N,N] := Assignment.cons d
    (Assignment.cons c (Assignment.cons b (Assignment.cons a C.emptyAssignment)))
  apply matrix_correct (C.Holds e)
  · intro s t
    rw [lambdaEq,Chain.holds_eq,val_fill,val_fill,lambdaVars,args_map]
    rfl
  · exact Chain.holds_bot
  · exact fun _ _ => Chain.holds_imp
  · exact fun _ _ => Chain.holds_and

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest
