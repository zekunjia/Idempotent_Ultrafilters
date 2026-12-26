module

public import Idempotent_Ultrafilters.LambdaCoreCompare
public import Idempotent_Ultrafilters.LambdaExLaw

/-! # Numerical tests for propositional connectives without arithmetic axioms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {a b : Term Γ N} {u m : Var Γ F} {p q : Form Γ}

theorem flip_succ (a : Term Γ N) : Bare H (isZero (flip a.succ)) := by
  have e : Bare H (Equal R (stop.app a) (.lam .zero)) :=
    .defining (.beta (.lam .zero) a)
  exact (Proof.defining (.recStep one stop a)).trans ((e.fn _).trans
    (.defining (.beta zero (flip a))))

theorem flip_iff (a : Term Γ N) : Bare H ((isZero (flip a)).iff (isZero a).neg) := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.intro
    exact .mp (.nonzero zero) ((flip_one (t := a) first).sym.trans (Proof.add first))
  · let n : Term (N::Γ) N := .var .zero
    let d := Form.imp (isZero n).neg (isZero (flip n))
    have i : Bare H (.all N d) := by
      apply Proof.induction d (.inr (.imp (.imp (.eq _ _) .bot) (.eq _ _)))
      · exact .intro (explode (.mp first (.eqRefl zero)))
      · exact .intro (flip_succ n)
    exact .spec a i

theorem test_or (a b : Term Γ N) :
    Bare H ((isZero ((signal.app a).app b)).iff ((isZero a).or (isZero b))) := by
  apply Proof.conj
  · exact .intro (.intro ((signal_nonzero (a := a) first b).sym.trans (Proof.add first)))
  · apply Proof.intro
    apply Lambda.split (isZero a)
    · exact signal_first first b
    · exact signal_later a (.mp (Proof.add first) first)

theorem dneg (p : Form Γ) : Bare H (p.neg.neg.iff p) :=
  .conj (.intro (.classical (.mp (Proof.add first) first)))
    (.intro (.intro (.mp first (Proof.add first))))

def implies (a b : Term Γ N) := (signal.app (flip a)).app b

theorem implication (a b : Term Γ N) :
    Bare H ((isZero (implies a b)).iff (.imp (isZero a) (isZero b))) :=
  (test_or (flip a) b).chain
    (((flip_iff a).negIff.chain (dneg _)).impIff (.conj (.intro first) (.intro first)))

theorem conjunction (p q : Form Γ) : Bare H ((Form.imp p q.neg).neg.iff (.and p q)) := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.conj
    · exact .classical (.mp (Proof.add first)
        (.intro (explode (.mp (Proof.add first) first))))
    · exact .classical (.mp (Proof.add first) (.intro (Proof.add first)))
  · exact .intro (.intro (.mp (.mp first (.left (Proof.add first))) (.right (Proof.add first))))

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
