module

public import Idempotent_Ultrafilters.LambdaCoreSignal

/-! # A numerical comparison functional from quantifier-free choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {a b : Term Γ N} {u m : Var Γ F} {p q : Form Γ}

def equalAt (f : Term Γ R) : Form Γ := .eq (f.app zero) (f.app one)

def criterion : Form (N::R::Γ) :=
  (isZero (.var .zero)).iff (equalAt (.var (.succ .zero)))

def compares (u : Var Γ F) : Form Γ :=
  .all R ((isZero (app (.var (.succ u)) (.var .zero))).iff (equalAt (.var .zero)))

theorem comparator : Bare H (.ex F (compares .zero)) := by
  have qf : QF (criterion (Γ := Γ)) :=
    .and (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))
  refine .mp (.ac criterion qf.numerical (.inr ⟨rfl,qf⟩)) (.gen ?_)
  apply Lambda.split (equalAt (.var .zero))
  · exact .witness zero (.conj (.intro (Proof.add first)) (.intro (.eqRefl zero)))
  · exact .witness one (.conj (.intro (explode (.mp (.nonzero zero) first)))
      (.intro (explode (.mp (Proof.add first) first))))

def pairInput (a b : Term Γ N) : Term Γ R :=
  .lam (.recursor a.wk (hold b.wk) (.var .zero))

theorem pair_eval (a b t : Term Γ N) :
    Bare H (.eq ((pairInput a b).app t) (.recursor a (hold b) t)) := by
  have e : Bare H (.eq ((pairInput a b).app t)
      (.recursor (a.wk.inst t) (hold (b.wk.inst t)) t)) :=
    .defining (.beta (.recursor a.wk (hold b.wk) (.var .zero)) t)
  rwa [drop_wk,drop_wk] at e

theorem comparison (u : Var Γ F) (h : compares u ∈ H) (a b : Term Γ N) :
    Bare H ((isZero (app (.var u) (pairInput a b))).iff (.eq a b)) := by
  have f : Bare H ((isZero (app (.var u) (pairInput a b))).iff (equalAt (pairInput a b))) :=
    .spec (pairInput a b) (.hyp h)
  have l : Bare H (.eq ((pairInput a b).app zero) a) :=
    (pair_eval a b zero).trans (.defining (.recZero _ _))
  have r : Bare H (.eq ((pairInput a b).app one) b) :=
    (pair_eval a b one).trans (hold_step a b zero)
  exact .conj (.intro (l.sym.add.trans ((Proof.mp f.left.add first).trans r.add)))
    (.intro (.mp f.right.add (l.add.trans (Proof.trans first r.sym.add))))

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
