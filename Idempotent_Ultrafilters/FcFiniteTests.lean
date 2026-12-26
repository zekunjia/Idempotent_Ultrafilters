module

public import Idempotent_Ultrafilters.FcFiniteTestsCore
public import Idempotent_Ultrafilters.FcPureLift

/-! # Closing numerical tests in the degree-two combinator calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest

open Fc.Henkin.Chain (compile compile_val)

def fcVars : ℕ → Fc.Term [Fc.N,Fc.N,Fc.N,Fc.N] Fc.N :=
  args (.num 0) (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))
    (.var (.there .here)) (.var .here)

def fcEq (p q : Pure) : Fc.Form [Fc.N,Fc.N,Fc.N,Fc.N] :=
  .eq ((compile p).fill fcVars) ((compile q).fill fcVars)

def fc (p : FiniteTest) : Fc.Form [] :=
  .all Fc.N (.all Fc.N (.all Fc.N (.all Fc.N (matrix fcEq .bot .imp .and p))))

theorem standard_fc (p : FiniteTest) (e : Fc.Env []) : (fc p).holds e ↔ Standard p := by
  simp only [fc,Fc.Form.holds,Standard]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let env : Fc.Env [Fc.N,Fc.N,Fc.N,Fc.N] := Fc.push d (Fc.push c (Fc.push b (Fc.push a e)))
  refine Iff.trans ?_ (withValues_val _ _)
  apply matrix_correct (fun v : Fc.Form [Fc.N,Fc.N,Fc.N,Fc.N] => v.holds env)
  · intro s t
    simp only [fcEq,Fc.Form.holds,Fc.Pure.eval,fcVars,args_map]
    rw [← compile_val s,← compile_val t]
    rfl
  · exact id
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ => Iff.rfl

theorem val_compile {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) {Γ : Fc.Ctx}
    (e : Fc.Henkin.Assignment C.tower Γ) (v : ℕ → Fc.Term Γ Fc.N) (p : Pure) :
    C.val e ((compile p).fill v) = C.calc (fun i => C.val e (v i)) p := by
  induction p with
  | var | zero => rfl
  | succ _ ih => exact congrArg C.succ ih
  | prim h _ ih => exact congrArg (C.unary h) ih
  | bin h _ _ ih jh => exact congrArg₂ (C.binary h) ih jh

open Fc.Henkin in
theorem holds_fc {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) (p : FiniteTest) :
    C.Holds C.emptyAssignment (fc p) ↔ Valid C.carrier p := by
  rw [valid_lift (C := C.carrier) (Fc.Henkin.embed_surjective C Fc.N)]
  simp only [fc,Fc.Henkin.Chain.holds_all]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let e : Fc.Henkin.Assignment C.tower [Fc.N,Fc.N,Fc.N,Fc.N] := Fc.Henkin.Assignment.cons d
    (Fc.Henkin.Assignment.cons c (Fc.Henkin.Assignment.cons b
      (Fc.Henkin.Assignment.cons a C.emptyAssignment)))
  apply matrix_correct (C.Holds e)
  · intro s t
    rw [fcEq,Fc.Henkin.Chain.holds_eq,val_compile,val_compile,fcVars,args_map]
    rfl
  · exact Fc.Henkin.Chain.holds_bot
  · exact fun _ _ => Fc.Henkin.Chain.holds_imp
  · exact fun _ _ => Fc.Henkin.Chain.holds_and

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest
