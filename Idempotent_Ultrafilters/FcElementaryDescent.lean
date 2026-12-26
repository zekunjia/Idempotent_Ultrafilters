module

public import Idempotent_Ultrafilters.FcElementaryComprehension

/-!
# Predecessor descent by numerical recursion

Iterating predecessor on a fixed pair permits diagonal arguments without
induction on a formula containing unbounded universal quantifiers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term Search

variable {Γ : Ctx} {H : List (Form Γ)}

def predecessor : Term Γ R := .app 2 R (.app 0 (arr 2 R) .recursor zero) (.K 0 0)
def prev (x : Term Γ N) := predecessor.atNum x

theorem prev_zero : BasicProof H (.eq (prev zero) zero) :=
  .defining (.recZero zero (K 0 0))

theorem prev_succ (x : Term Γ N) : BasicProof H (.eq (prev x.succ) x) :=
  (Proof.defining (.recStep zero (K 0 0) x)).trans (.defining (.const x (prev x)))

theorem pred_inverse {x : Term Γ N} (h : BasicProof H (isZero x).neg) :
    BasicProof H (.eq (prev x).succ x) := by
  let n : Term (N::Γ) N := .var .here
  let p := Form.imp (isZero n).neg (.eq (prev n).succ n)
  have d : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
    · exact .intro (explode (.mp first (.refl zero)))
    exact .intro ((prev_succ n).arg (n := 0) (t := N) (.prim 0 Nat.succ Primrec.succ))
  exact .mp (d.spec x) h

def decrement : Term Γ (low 2) := constant 0 predecessor
def descendBy (x i : Term Γ N) := iter x decrement i

theorem descend_zero (x : Term Γ N) : BasicProof H (.eq (descendBy x zero) x) :=
  .defining (.recZero x decrement)

theorem descend_next (x i : Term Γ N) :
    BasicProof H (.eq (descendBy x i.succ) (prev (descendBy x i))) := by
  have e : BasicProof H (.eq (app 0 R decrement i) predecessor) :=
    .defining (.const predecessor i)
  exact (Proof.defining (.recStep x decrement i)).trans (e.fn (n := 0) (t := N) _)

theorem wk_advance (x : Term Γ N) : x.wk.subst advance = x.wk (u := N) := by
  rw [Term.wk,Term.subst_subst]
  rfl

theorem descend_shift (x i : Term Γ N) :
    BasicProof H (.eq (descendBy x.succ i.succ) (descendBy x i)) := by
  let j : Term (N::Γ) N := .var .here
  let p := Form.eq (descendBy x.wk.succ j.succ) (descendBy x.wk j)
  have d : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.eq _ _)))
    · let b := x.wk.subst (plug (zero (Γ := Γ)))
      exact (descend_next b.succ zero).trans <|
        ((descend_zero b.succ).arg (n := 0) (t := N) predecessor).trans <|
        (prev_succ b).trans (descend_zero b).sym
    · have ih : BasicProof (p::up H N) p := first
      change BasicProof _ (.eq (descendBy (x.wk.subst advance).succ j.succ.succ)
        (descendBy (x.wk.subst advance) j.succ))
      rw [wk_advance]
      exact (descend_next x.wk.succ j.succ).trans
        ((ih.arg (n := 0) (t := N) predecessor).trans (descend_next x.wk j).sym)
  have e : BasicProof H (.eq (descendBy (x.wk.subst (plug i)).succ i.succ)
      (descendBy (x.wk.subst (plug i)) i)) := d.spec i
  rwa [Term.drop_wk] at e

theorem descend_self (x : Term Γ N) :
    BasicProof H (isZero (descendBy x x)) := by
  let j : Term (N::Γ) N := .var .here
  let p := isZero (descendBy j j)
  have d : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.eq _ _)))
    · exact descend_zero _
    exact (descend_shift j j).trans first
  exact d.spec x

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
