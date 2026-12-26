module

public import Idempotent_Ultrafilters.LambdaLowLocal

/-!
# Induction and choice for quantifier-free matrices

The complete induction and choice schemes quantify only over low sorts,
even when the matrices have parameters of higher types. This lets us
transfer the two schemes directly from the deciding diagram.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Henkin

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {C : Diagram (logic rules)} {e : Assignment C.tower Γ}

private theorem force_scheme {p : Form Γ} (a : LocalForm p) (d : Derive rules [] p) :
    Force C e p :=
  a.force.mpr (Diagram.proof (H := []) d (by simp))

theorem force_induction {p : Form (N::Γ)} (q : QF p) (hz : Force C e (p.inst .zero))
    (hs : ∀ x : Thread C.tower N, Force C (Assignment.cons x e) p →
      Force C (Assignment.cons x e) (p.subst advance)) :
    Force C e (.all N p) := by
  have a := qf_local q
  have localInd : LocalForm (.imp (p.inst .zero)
      (.imp (.all N (.imp p (p.subst advance))) (.all N p))) :=
    ⟨a.subst (Subst.single .zero), ⟨Or.inl rfl, a, a.subst advance⟩, Or.inl rfl, a⟩
  have d := force_scheme (e := e) localInd (Derive.inductionScheme q)
  exact d hz (fun x _ => hs x)

theorem force_choice {p : Form (N::R::Γ)} (q : QF p) : Force C e (choice R p) :=
  force_scheme (choice_local (qf_local q)) (.ac p q)

end Idempotent_Ultrafilters.Higher.Lambda.Low
