module

public import Idempotent_Ultrafilters.LambdaSearch
public import Idempotent_Ultrafilters.LambdaTransport

/-! # Explicit zero test and addition by numerical recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

def inc : Term Γ (N ⇒ₜ R) := .lam (.lam (.succ (.var .zero)))
def add (i j : Term Γ N) : Term Γ N := .recursor i inc j

def stop : Term Γ (N ⇒ₜ R) := .lam (.lam .zero)
def flip (x : Term Γ N) : Term Γ N := .recursor one stop x
def opposite (f : Term Γ R) : Term Γ R :=
  .lam (flip (f.wk.app (.var .zero)))

theorem add_zero (i : Term Γ N) : Bare H (.eq (add i zero) i) :=
  .defining (.recZero _ _)

theorem add_succ (i j : Term Γ N) : Bare H (.eq (add i j.succ) (add i j).succ) := by
  have e : Bare H (Equal R (inc.app j) (.lam (.succ (.var .zero)))) :=
    .defining (.beta (.lam (.succ (.var .zero))) j)
  exact (Proof.defining (.recStep i inc j)).trans ((e.fn _).trans
    (.defining (.beta (.succ (.var .zero)) (add i j))))

theorem flip_one {t : Term Γ N} (a : Bare H (isZero t)) :
    Bare H (.eq (flip t) one) := by
  have z : Bare H (.eq (flip t) (flip zero)) := by
    let p : Form (N :: Γ) := .eq (flip t.wk) (flip (.var .zero))
    have v : Bare H (.eq (flip (t.wk.inst t)) (flip t)) := by
      rw [drop_wk]
      exact Proof.eqRefl _
    have w : Bare H (.eq (flip (t.wk.inst zero)) (flip zero)) := .replace p a v
    rwa [drop_wk] at w
  exact z.trans (.defining (.recZero _ _))

theorem opposite_barred {x : Term Γ R} {k : Term Γ N}
    (a : Bare H (isZero (x.app k))) (b : Bare H (isZero ((opposite x).app k))) :
    Bare H .bot := by
  have e : Bare H (.eq ((opposite x).app k) (flip ((x.wk.inst k).app k))) :=
    .defining (.beta (flip (x.wk.app (.var .zero))) k)
  rw [drop_wk] at e
  have he : Bare H (.eq ((opposite x).app k) one) :=
    e.trans (flip_one a)
  exact .mp (.nonzero zero) (he.sym.trans b)

def later (f : Term Γ R) (i : Term Γ N) : Form Γ :=
  .ex N (isZero (f.wk.app (add i.wk.succ (.var .zero))))

def requirements (u : Var Γ F) : Form Γ :=
  let x : Term (R :: Γ) R := .var .zero
  let U : Term (R :: Γ) F := .var (.succ u)
  .and (.all R ((mem U x).or (mem U (opposite x))))
    (.all R (.imp (mem U x) (.all N (later x.wk (.var .zero)))))

theorem find (h : Bare H (requirements u)) (x : Term Γ R)
    (a : Bare H (mem (.var u) x)) (i : Term Γ N) :
    Bare H (later x i) := by
  have z : Bare H (.ex N (isZero ((x.wk.wk.subst (Subst.lift (Subst.single i))).app
      (add i.wk.succ (.var .zero))))) := .spec i (.mp (.spec x h.right) a)
  rw [drop_middle] at z
  exact z

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
