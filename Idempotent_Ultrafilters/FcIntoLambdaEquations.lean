module

public import Idempotent_Ultrafilters.FcIntoLambdaSyntax

/-!
# Verification of the elementary defining equations

An application of the successor constant is related to the native successor
by beta reduction. The recursor, gate, and complement equations are checked
as derivations, rather than as equalities only at standard arguments.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree Ty
open Lambda.Search Lambda.CoreSearch
open scoped Lambda

variable {Γ : Ctx} {t : Ty} {H : List (Lambda.Form (context Γ))}

theorem term_succ (a : Term Γ N) :
    term a.succ = Lambda.Term.suc.app (term a) :=
  congrArg (fun f : Lambda.Term [] Lambda.R =>
    (Lambda.Term.inject (context Γ) f).app (term a)) symbol_succ

theorem term_gate (a b : Term Γ N) :
    term (gate.two a b) = (signal.app (term a)).app (term b) :=
  congrArg (fun f : Lambda.Term [] (Lambda.N ⇒ₜ Lambda.R) =>
    ((Lambda.Term.inject (context Γ) f).app (term a)).app (term b)) symbol_gate

theorem term_bit (a : Term Γ N) :
    term (complementBit.atNum a) =
      (Lambda.Term.lam (flip (Lambda.Term.var .zero))).app (term a) :=
  congrArg (fun f : Lambda.Term [] Lambda.R =>
    (Lambda.Term.inject (context Γ) f).app (term a)) symbol_bit

theorem succ_eq (a : Term Γ N) : Lambda.Bare H (.eq (term a.succ) (term a).succ) := by
  rw [term_succ]
  exact .defining (.beta (.succ (.var .zero)) (term a))

theorem bit_eq (a : Term Γ N) :
    Lambda.Bare H (.eq (term (complementBit.atNum a)) (flip (term a))) := by
  rw [term_bit]
  exact .defining (.beta (flip (.var .zero)) (term a))

theorem iter_eq (a : Term Γ N) (f : Term Γ (low 2)) (n : Term Γ N) :
    Lambda.Bare [] (.eq (term (Term.iter a f n))
      (.recursor (term a) (term f) (term n))) :=
  Lambda.Term.recConst_apply _ _ _

theorem equation {a b : Term Γ t} (d : Equation Γ a b .elementary) :
    Lambda.Bare [] (Lambda.Equal (embed t) (term a) (term b)) := by
  cases d with
  | numeral i => exact succ_eq (.num i)
  | gateZero b =>
    rw [term_gate]
    exact signal_zero _
  | gateStep a b =>
    rw [term_gate]
    have d : Lambda.Bare [] (Lambda.Equal Lambda.R (signal.app (term a.succ))
        (signal.app (term a).succ)) :=
      Lambda.Proof.extArg (a := term a.succ) (b := (term a).succ) (succ_eq a) signal
    exact (d.fn _).trans (signal_succ _ _)
  | bitZero =>
    exact (bit_eq (.num 0)).trans (.defining (.recZero _ _))
  | bitStep a =>
    rw [term_bit]
    exact ((succ_eq a).arg (.lam (flip (.var .zero)))).trans
      (Lambda.Proof.trans (.defining (.beta (flip (.var .zero)) (term a).succ))
        (flip_succ _))
  | recZero x f =>
    exact (iter_eq x f (.num 0)).trans (.defining (.recZero _ _))
  | recStep x f n =>
    let r := (Lambda.Term.recConst.app (term x)).app (term f)
    have a : Lambda.Bare [] (.eq (r.app (term n).succ)
        (.recursor (term x) (term f) (term n).succ)) :=
      Lambda.Term.recConst_apply _ _ _
    exact ((succ_eq n).arg r).trans (a.trans (Lambda.Proof.trans
      (.defining (.recStep _ _ _)) ((iter_eq x f n).sym.arg ((term f).app (term n)))))
  | @const _ r s x y =>
    cases r <;> cases s <;> exact .defining (.K (term x) (term y))
  | distribute f g n =>
    exact .defining (.S (term f) (term g) (term n))

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
