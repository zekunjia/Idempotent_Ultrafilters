module

public import Idempotent_Ultrafilters.SearchBudgetNative
public import Idempotent_Ultrafilters.ArithmeticBudgetTail
public import Idempotent_Ultrafilters.SearchExtraLambda

/-!
# Identifying the two native statements

The comparison is external to the restricted proofs. It holds in every
deciding chain, not merely at standard inputs: the combinatory subtraction
uses the very same recursor and decrement as the fixed program vocabulary.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

open Henkin Term

variable {Γ : Ctx} {C : Chain .recursion} {e : Assignment C.tower Γ}

private theorem rec_value (a : Term Γ N) (b : Term Γ (N ⇒ₜ R)) (i : Term Γ N) :
    C.val e (((recConst.app a).app b).app i) = C.val e (.recursor a b i) := by
  rw [Chain.val_app,Chain.val_app,Chain.val_app]
  unfold recConst
  change apply C (apply C (apply C _ (embed C (e.eval a))) (embed C (e.eval b)))
    (embed C (e.eval i)) = _
  rw [Chain.val_lam,Chain.val_lam,Chain.val_lam,Chain.val_recursor,Chain.val_recursor]
  rfl

private theorem dec_value : C.val e Combs.dec = C.val e Minimal.decrement := by
  apply Chain.funext
  intro i
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  apply Chain.funext
  intro j
  obtain ⟨b,rfl⟩ := embed_surjective C N j
  rw [Combs.dec,K,Chain.val_app]
  change apply C (apply C (apply C _ (embed C (e.eval Combs.pred))) _) _ = _
  rw [Chain.val_lam,Chain.val_lam,Minimal.decrement,Chain.val_lam,Chain.val_lam]
  change apply C (C.val e Combs.pred) (embed C b) = _
  rw [Combs.pred,Chain.val_app,Chain.val_app]
  change apply C (apply C (apply C _ (embed C (e.eval .zero))) (embed C (e.eval (K N N))))
    (embed C b) = _
  rw [recConst,Chain.val_lam,Chain.val_lam,Chain.val_lam,Minimal.lower,Chain.val_recursor,
    Chain.val_recursor]
  rfl

private theorem minus_value (l : Syntax) (x y : Expr Γ N) :
    C.val e (l.term (.sub x y)) =
      C.val e ((Minimal.subtraction.app (l.term x)).app (l.term y)) := by
  have h : C.val e ((Minimal.subtraction.app (l.term x)).app (l.term y)) =
      C.val e (Minimal.sub (l.term x) (l.term y)) := by
    rw [Chain.val_app,Chain.val_app,Minimal.subtraction]
    change apply C (apply C _ (embed C (e.eval (l.term x)))) (embed C (e.eval (l.term y))) = _
    rw [Chain.val_lam,Chain.val_lam,Minimal.sub,Minimal.sub,Chain.val_recursor,Chain.val_recursor]
    rfl
  rw [h]
  cases l with
  | loops => rfl
  | combs =>
    change C.val e (Combs.sub _ _) = _
    rw [Combs.sub,Combs.minus,rec_value,Minimal.sub,Chain.val_recursor,Chain.val_recursor,dec_value]

private theorem bar_value (l : Syntax) (v : Var Γ R) :
    C.val e (l.term (.bar (.var v))) = C.val e (Minimal.invert (.var v)) := by
  apply Chain.funext
  intro i
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  let x : Expr (N::Γ) R := .var (.succ v)
  let j : Expr (N::Γ) N := .var .zero
  let w : Assignment C.tower (N::Γ) := Assignment.cons a e
  have b : C.val w (l.term (.app (.bar x) j)) =
      C.val w (l.term (.sub .one (.app x j))) := by
    rw [← Chain.holds_eq]
    apply Chain.proof (H := [])
    · cases l with
      | loops =>
        exact Proof.defining (.beta (Loops.sub Loops.one
          ((Syntax.loops.term x).wk.app (.var .zero))) (Syntax.loops.term j))
      | combs => exact (Combs.compute (.barAt x j)).conv.proof
    · simp
  rw [minus_value] at b
  rw [Minimal.invert,Chain.val_lam,Minimal.complement,Chain.val_app]
  change _ = apply C _ (embed C (w.eval ((Term.var v).wk.app (.var .zero))))
  rw [Chain.val_lam]
  rw [← Chain.val_wk (e := e) (l.term (.bar (.var v))) a,← Syntax.term_wk]
  change C.val w (l.term (.app (.bar x) j)) = _
  rw [b,Chain.val_app,Chain.val_app,Minimal.subtraction]
  change apply C (apply C _ (embed C (w.eval (l.term .one))))
    (embed C (w.eval (l.term (.app x j)))) = _
  rw [Chain.val_lam,Chain.val_lam,Minimal.sub,Minimal.sub,Chain.val_recursor,Chain.val_recursor]
  cases l
  · rfl
  · change apply C (C.recurse (C.val w (suc.app zero)) _) _ = _
    rw [Chain.val_app]
    change apply C (C.recurse (apply C _ (embed C (w.eval zero))) _) _ = _
    rw [suc,Chain.val_lam,Chain.val_succ,Search.one,Chain.val_succ]
    rfl

/-- The antecedent is exactly the interpretation of the projected first
and fourth clauses, even for nonstandard arguments. -/
theorem inputs_match (l : Syntax) {V : PRCode.Vocabulary} (k : V.Core) (u : Var Γ F) :
    C.Holds e (l.form (inputs u)) ↔ C.Holds e ((Search.clauses u).expand V.expansion) := by
  rw [Minimal.inputs_exact k]
  change C.Holds e (.and (.all R (.imp (Form.neg (.eq _ _)) (.eq _ _)))
    (.all R (.imp (.eq _ _) (.all N (.ex N (.and (Form.neg (.eq _ _)) (.eq _ _))))))) ↔ _
  rw [Minimal.inputs,Chain.holds_and,Chain.holds_and]
  apply and_congr
  · rw [Chain.holds_all,Chain.holds_all]
    apply forall_congr'
    intro a
    rw [Form.or,Chain.holds_imp,Chain.holds_imp]
    apply imp_congr Iff.rfl
    rw [Lambda.mem,Chain.holds_eq,Chain.holds_eq,Syntax.term,Syntax.term,
      Chain.val_app,Chain.val_app]
    rw [bar_value l]
    rfl
  rw [Chain.holds_all,Chain.holds_all]
  apply forall_congr'
  intro a
  rw [Chain.holds_imp,Chain.holds_imp]
  apply imp_congr Iff.rfl
  rw [Chain.holds_all,Chain.holds_all]
  apply forall_congr'
  intro b
  rw [Minimal.strictTail,Chain.holds_ex,Chain.holds_ex]
  apply exists_congr
  intro d
  rw [Chain.holds_and,Chain.holds_and]
  apply and_congr _ Iff.rfl
  rw [Chain.holds_neg,Chain.holds_neg,Search.isZero,Chain.holds_eq,Chain.holds_eq]
  rw [minus_value l]
  rfl

theorem statement_match (l : Syntax) {V : PRCode.Vocabulary} (k : V.Core)
    {w : Assignment C.tower []} :
    C.Holds w (statement l) ↔ C.Holds w (Search.two.expand V.expansion) := by
  rw [statement,Search.two,Form.expand,Chain.holds_all,Chain.holds_all]
  apply forall_congr'
  intro a
  rw [Form.expand,Chain.holds_imp,Chain.holds_imp]
  exact imp_congr (inputs_match l k _) Iff.rfl

end Idempotent_Ultrafilters.Higher.Lambda.Budget
