module

public import Idempotent_Ultrafilters.LambdaBracket
public import Idempotent_Ultrafilters.LambdaValues

/-!
# Abstraction, extensionality and recursion in the quotient

Extensionality uses the quantifier truth lemma, so it suffices to test
arguments in the quotient itself. The recursion operation is interpreted
from a closed term and makes no standardness assumption on the numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

open Filter

variable {rules : ArithmeticRules}

variable {C : Chain rules} {σ τ : Ty} {Γ : Ctx} {e : Assignment C.tower Γ}

theorem val_lam (b : Term (σ :: Γ) τ) (x : Thread C.tower σ) :
    apply C (C.val e (.lam b)) (embed C x) = C.val (Assignment.cons x e) b := by
  apply (embed_eq C).mpr
  refine Eventually.of_forall fun n => ?_
  change C.At n (Equal τ
    ((b.subst (Subst.lift (e.atStage n))).lam.app (x.val n))
    (b.subst (Assignment.atStage (Assignment.cons x e) n)))
  rw [← Assignment.term_inst e x b n]
  exact .defining (.beta _ _)

theorem val_wk (b : Term Γ τ) (x : Thread C.tower σ) :
    C.val (Assignment.cons x e) b.wk = C.val e b := by
  apply (embed_eq C).mpr
  refine Eventually.of_forall fun n => ?_
  change C.At n (Equal τ (b.wk.subst (Assignment.atStage (Assignment.cons x e) n))
    (b.subst (e.atStage n)))
  rw [Term.wk,Term.rename_subst]
  exact .refl _

def emptyAssignment (C : Chain rules) : Assignment C.tower [] := fun v => nomatch v

theorem funext {f g : Elem C (σ ⇒ₜ τ)} (h : ∀ x, apply C f x = apply C g x) : f = g := by
  obtain ⟨u,rfl⟩ := embed_surjective C _ f
  obtain ⟨v,rfl⟩ := embed_surjective C _ g
  let a : Assignment C.tower [σ ⇒ₜ τ,σ ⇒ₜ τ] :=
    Assignment.cons u (Assignment.cons v C.emptyAssignment)
  change C.val a (.var .zero) = C.val a (.var (.succ .zero))
  rw [← holds_equal, Equal, holds_all]
  intro x
  rw [holds_equal,val_app,val_app,val_wk,val_wk]
  exact h (embed C x)

def recurse (C : Chain rules) (a : C.Num) (f : Elem C (N ⇒ₜ R)) : Elem C R :=
  apply C (apply C (C.val C.emptyAssignment Term.recConst) a) f

theorem val_recursor (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (i : Term Γ N) :
    C.val e (.recursor a f i) = apply C (C.recurse (C.val e a) (C.val e f)) (C.val e i) := by
  unfold recurse Term.recConst
  change _ = apply C (apply C (apply C _ (embed C (e.eval a))) (embed C (e.eval f)))
    (embed C (e.eval i))
  rw [val_lam,val_lam,val_lam]
  rfl

theorem recurse_zero (C : Chain rules) (a : C.Num) (f : Elem C (N ⇒ₜ R)) :
    apply C (C.recurse a f) C.zero = a := by
  obtain ⟨u,rfl⟩ := embed_surjective C _ a
  obtain ⟨v,rfl⟩ := embed_surjective C _ f
  let s : Assignment C.tower [N,N ⇒ₜ R] := Assignment.cons u (Assignment.cons v C.emptyAssignment)
  let x : Term [N,N ⇒ₜ R] N := .var .zero
  let y : Term [N,N ⇒ₜ R] (N ⇒ₜ R) := .var (.succ .zero)
  change apply C (C.recurse (C.val s x) (C.val s y)) (C.val s .zero) = C.val s x
  rw [← val_recursor,← holds_equal]
  exact proof (H := []) (.defining (.recZero x y)) (by simp)

theorem recurse_succ (C : Chain rules) (a : C.Num) (f : Elem C (N ⇒ₜ R)) (i : C.Num) :
    apply C (C.recurse a f) (C.succ i) =
      apply C (apply C f i) (apply C (C.recurse a f) i) := by
  obtain ⟨u,rfl⟩ := embed_surjective C _ a
  obtain ⟨v,rfl⟩ := embed_surjective C _ f
  obtain ⟨w,rfl⟩ := embed_surjective C _ i
  let s : Assignment C.tower [N,N ⇒ₜ R,N] :=
    Assignment.cons u (Assignment.cons v (Assignment.cons w C.emptyAssignment))
  let x : Term [N,N ⇒ₜ R,N] N := .var .zero
  let y : Term [N,N ⇒ₜ R,N] (N ⇒ₜ R) := .var (.succ .zero)
  let j : Term [N,N ⇒ₜ R,N] N := .var (.succ (.succ .zero))
  have e : C.Holds s (Equal N (.recursor x y j.succ) ((y.app j).app (.recursor x y j))) :=
    proof (H := []) (.defining (.recStep x y j)) (by simp)
  rw [holds_equal,val_recursor,val_succ,val_app,val_app,val_recursor] at e
  exact e

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
