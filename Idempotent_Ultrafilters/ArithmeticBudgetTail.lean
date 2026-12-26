module

public import Idempotent_Ultrafilters.ArithmeticBudgetSum
public import Idempotent_Ultrafilters.ProgramExpansion

/-!
# From a literal strict tail to a successor-offset tail

The two program heads below are the actual closed terms selected by
the core vocabulary. The proof never transports equality of functions
through a higher-type variable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Term CoreSearch Henkin Search

variable {Γ : Ctx}

def subtraction : Term Γ (N ⇒ₜ R) :=
  .lam (.lam (sub (.var (.succ .zero)) (.var .zero)))

def complement : Term Γ R := .lam (sub one (.var .zero))

def invert (x : Term Γ R) : Term Γ R :=
  .lam (complement.app (x.wk.app (.var .zero)))

def strictTail (x : Term Γ R) (i : Term Γ N) :=
  Form.ex N (.and (isZero ((subtraction.app (.var .zero)).app i.wk)).neg
    (isZero (x.wk.app (.var .zero))))

def inputs (u : Var Γ F) : Form Γ :=
  let x : Term (R::Γ) R := .var .zero
  let U : Term (R::Γ) F := .var (.succ u)
  .and (.all R ((mem U x).or (mem U (invert x))))
    (.all R (.imp (mem U x) (.all N (strictTail x.wk (.var .zero)))))

open PRCode.Vocabulary in
theorem inputs_exact {V : PRCode.Vocabulary} (a : V.Core) (u : Var Γ F) :
    (clauses u).expand V.expansion = inputs u := by
  have e : V.twoCode Primrec.nat_sub = PRCode.sub := prescribed V.second
    (a.two (by simp [core2])) (funext fun x => funext (PRCode.std_minus x)) _
  have f : V.oneCode (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) = PRCode.bar :=
    prescribed V.first (a.one (by simp [core1])) (funext PRCode.std_bar) _
  have s {Δ : Ctx} : inject Δ (V.expansion.binary Primrec.nat_sub).val = subtraction := by
    change inject Δ (V.twoCode Primrec.nat_sub).compile = _
    rw [e]
    rfl
  have b {Δ : Ctx} :
      inject Δ (V.expansion.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).val = complement := by
    change inject Δ (V.oneCode _).compile = _
    rw [f]
    rfl
  simp only [clauses,Form.or,Form.neg,bar,mem,above,diff,Search.sub,isZero,Form.expand,
    Term.expand,s,b]
  rfl

namespace Resources

variable {L : Logic} (k : Resources L) {H : List (Form Γ)}

include k

theorem subtraction_eq (x y : Term Γ N) :
    L.derives H (.eq ((subtraction.app x).app y) (sub x y)) := by
  let b : Term (N::Γ) R := .lam (sub (.var (.succ .zero)) (.var .zero))
  have h : L.derives H (.eq ((subtraction.app x).app y) (sub (x.wk.inst y) y)) :=
    k.trans (k.atNum (.beta b x) y) (k.equation (.beta (sub x.wk (.var .zero)) y))
  rwa [drop_wk] at h

theorem literal_clash (x : Term Γ R) (i : Term Γ N)
    (a : L.derives H (isZero (x.app i))) (b : L.derives H (isZero ((invert x).app i))) :
    L.derives H .bot := by
  have e : L.derives H (.eq ((invert x).app i) (complement.app ((x.wk.inst i).app i))) :=
    k.equation (.beta (complement.app (x.wk.app (.var .zero))) i)
  rw [drop_wk] at e
  have r : L.derives H (.eq ((invert x).app i) one) :=
    k.trans e (k.trans (k.arg a complement)
      (k.trans (k.equation (.beta (sub one (.var .zero)) zero))
        (k.equation (.recZero one decrement))))
  exact L.mp k.nonzero (k.trans (k.sym r) b)

theorem later_witness (x : Term Γ R) (i w : Term Γ N)
    (d : L.derives H (isZero (x.app (add i.succ w)))) : L.derives H (later x i) := by
  apply L.witness k.num w
  change L.derives H (isZero ((x.wk.inst w).app (add (i.wk.inst w).succ w)))
  rwa [drop_wk,drop_wk]

theorem offset_tail (x : Term Γ R) (i : Term Γ N)
    (d : L.derives H (strictTail x i)) : L.derives H (later x i) := by
  apply L.obtain k.num d
  let a : Term (N::Γ) N := .var .zero
  let y : Term (N::Γ) N := i.wk
  let q := Form.and (isZero ((subtraction.app a).app y)).neg (isZero (x.wk.app a))
  have e : L.derives (q::up H N) (isZero (sub a y)).neg :=
    L.intro (L.mp (L.add (L.left L.first)) (k.trans (k.subtraction_eq a y) L.first))
  have h := k.arg (k.subtract_offset a y e) x.wk
  have t := k.later_witness x.wk y (lower (sub a y)) (k.trans h (L.right L.first))
  change L.derives _ (.ex N (isZero ((x.wk.subst
    (Subst.lift (fun v => .var (.succ (τ := N) v)))).app
      (add (i.wk.subst (Subst.lift (fun v => .var (.succ (τ := N) v)))).succ (.var .zero)))))
  rw [Term.wk_subst,Term.wk_subst,← Term.wk_eq_subst,← Term.wk_eq_subst]
  exact t

end Resources
end Idempotent_Ultrafilters.Higher.Lambda.Minimal
