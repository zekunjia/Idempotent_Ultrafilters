module

public import Idempotent_Ultrafilters.LambdaLowLink
public import Idempotent_Ultrafilters.LambdaLowRec

/-! # Evaluation of typed abbreviations in a three-sort diagram -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

variable {e f : Assignment C.tower Γ}

theorem Seen.lam (e : Assignment C.tower Γ) (b : Term (σ::Γ) τ) (x : Thread C.tower σ) :
    Seen C ((e.eval b.lam).app x) (Assignment.eval (Assignment.cons x e) b) := by
  refine Eventually.of_forall fun n => ?_
  change Observe rules _ ((b.subst (Subst.lift (e.atStage n))).lam.app (x.val n))
    (b.subst (Assignment.atStage (Assignment.cons x e) n))
  rw [← Assignment.term_inst e x b n]
  exact .of_equation (.beta _ _)

theorem Related.val (h : Related C e f) (t : Term Γ σ) :
    Link C σ (e.eval t) (f.eval t) := by
  induction t with
  | var v => exact h v
  | zero => rw [Link]; exact Seen.refl _
  | succ t ih =>
    specialize ih h
    rw [Link] at ih ⊢
    filter_upwards [ih] with n d
    exact d.map (.succ (.var .zero))
  | prim a =>
    rw [Link]
    intro i j d
    rw [Link] at d ⊢
    exact d.arg (e.eval (.prim a))
  | bin a =>
    rw [Link]
    intro i j d
    rw [Link] at d
    rw [Link]
    intro u v b
    rw [Link] at b ⊢
    exact ((d.arg (e.eval (.bin a))).fn u).trans (b.arg ((e.eval (.bin a)).app j))
  | app _ _ ih jh => exact (ih h).app (jh h)
  | lam b ih =>
    rw [Link]
    intro i j d
    exact ((ih (h.cons d)).change_left (Seen.lam e b i)).change_right (Seen.lam f b j).symm
  | recursor x m n a b c =>
    specialize a h
    specialize b h
    specialize c h
    rw [Link] at a c ⊢
    refine iter_congr (f := e.eval m) (g := f.eval m) a ?_ c
    intro i y
    have ri : Link C N i i := by rw [Link]; exact .refl _
    have ry : Link C N y y := by rw [Link]; exact .refl _
    exact (show Link C N _ _ from (b.app ri).app ry)

end Idempotent_Ultrafilters.Higher.Lambda.Low
