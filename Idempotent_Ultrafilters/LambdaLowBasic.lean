module

public import Idempotent_Ultrafilters.LambdaLowLocal

/-! # Successor axioms and defining equations on extensional threads -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Filter Henkin

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {σ : Ty} {C : Diagram (logic rules)} {e : Assignment C.tower Γ}

theorem force_injective (x y : Term Γ N) :
    Force C e (.imp (.eq x.succ y.succ) (.eq x y)) := by
  refine (LocalForm.force ?_).mpr ?_
  · exact ⟨trivial, trivial⟩
  exact Diagram.proof (H := []) (Derive.injective x y) (by simp)

theorem force_nonzero (x : Term Γ N) : Force C e (Form.eq x.succ .zero).neg := by
  refine (LocalForm.force ?_).mpr ?_
  · exact ⟨trivial, trivial⟩
  exact Diagram.proof (H := []) (Derive.nonzero x) (by simp)

theorem equation_link {x y : Term Γ σ} (h : Related C e e) (d : Equation Γ x y rules) :
    Link C σ (e.eval x) (e.eval y) :=
  (h.val x).change_right (Eventually.of_forall fun n =>
    Observe.of_equation (d.subst (e.atStage n)))

end Idempotent_Ultrafilters.Higher.Lambda.Low
