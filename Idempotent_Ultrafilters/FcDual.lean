module

public import Idempotent_Ultrafilters.FcFusion
public import Idempotent_Ultrafilters.FcRules

/-! # Quantifier duality in the combinator calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

theorem Proof.notEx {rules : ArithmeticRules} {H : List (Form Γ)} {t : Ty} {p : Form (t::Γ)} :
    Proof false H ((Form.ex t p.neg).neg.iff (.all t p)) rules := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.gen
    apply Proof.classical
    change Proof false (p.neg::(Form.ex t p.neg).wk.neg::up H t) .bot rules
    apply Proof.mp (Proof.add first)
    change Proof false _ (.ex t (p.neg.subst (lift (fun v => .var (Var.there (s := t) v))))) rules
    apply Proof.witness (.var .here)
    rw [Form.inst_up]
    exact first
  · apply Proof.intro
    apply Proof.intro
    apply Proof.obtain first
    change Proof false (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t) .bot rules
    apply Proof.mp first
    have a : Proof false (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t)
        (.all t (p.subst (lift (fun v => .var (Var.there (s := t) v))))) rules :=
      (Proof.add first).add
    have b := a.spec (.var .here)
    rwa [Form.inst_up] at b

end Idempotent_Ultrafilters.Higher.Fc
