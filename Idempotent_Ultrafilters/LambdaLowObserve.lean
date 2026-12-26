module

public import Idempotent_Ultrafilters.LambdaLowProof

/-! # Numerical observation of definitional abbreviations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {H : List (Form Γ)} {a b c : Term Γ N}

theorem Derive.sym (h : Derive rules H (.eq a b)) : Derive rules H (.eq b a) := by
  have g := Derive.replace (.inl rfl) (.eq (.var .zero) a.wk) h
  simp only [Form.inst,Form.subst,Term.subst,Subst.single] at g
  change Derive rules H (.eq a (a.wk.inst a)) → Derive rules H (.eq b (a.wk.inst b)) at g
  rw [Term.drop_wk,Term.drop_wk] at g
  exact g (.refl a)

theorem Derive.trans (h : Derive rules H (.eq a b)) (g : Derive rules H (.eq b c)) :
    Derive rules H (.eq a c) := by
  have d := Derive.replace (.inl rfl) (.eq a.wk (.var .zero)) g
  change Derive rules H (.eq (a.wk.inst b) b) → Derive rules H (.eq (a.wk.inst c) c) at d
  rw [Term.drop_wk,Term.drop_wk] at d
  exact d h

def Observe (rules : ArithmeticRules) (H : List (Form Γ)) (x y : Term Γ σ) : Prop :=
  ∀ q : Term (σ::Γ) N, Derive rules H (.eq (q.inst x) (q.inst y))

variable {x y z : Term Γ σ}

theorem Observe.refl (x : Term Γ σ) : Observe rules H x x := fun _ => .refl _
theorem Observe.sym (h : Observe rules H x y) : Observe rules H y x := fun q => (h q).sym
theorem Observe.trans (h : Observe rules H x y) (g : Observe rules H y z) : Observe rules H x z :=
  fun q => (h q).trans (g q)

theorem Observe.test (h : Observe rules H a b) : Derive rules H (.eq a b) := h (.var .zero)

theorem Observe.of_small (s : Small σ) (h : Derive rules H (Equal σ x y)) : Observe rules H x y := by
  intro q
  have d := Derive.replace s (.eq (q.inst x).wk q) h
  change Derive rules H (.eq ((q.inst x).wk.inst x) (q.inst x)) →
    Derive rules H (.eq ((q.inst x).wk.inst y) (q.inst y)) at d
  rw [Term.drop_wk,Term.drop_wk] at d
  exact d (.refl _)

private def plug (w : Term (σ::Γ) τ) : Subst (τ::Γ) (σ::Γ)
  | _, .zero => w
  | _, .succ v => .var (.succ v)

private theorem plug_eq (q : Term (τ::Γ) N) (w : Term (σ::Γ) τ) (a : Term Γ σ) :
    (q.subst (plug w)).inst a = q.inst (w.inst a) := by
  rw [Term.inst,Term.subst_subst,Term.inst]
  congr 1
  funext t v
  cases v <;> rfl

theorem Observe.map (h : Observe rules H x y) (w : Term (σ::Γ) τ) :
    Observe rules H (w.inst x) (w.inst y) := by
  intro q
  simpa only [plug_eq] using h (q.subst (plug w))

theorem Observe.fn {f g : Term Γ (σ ⇒ₜ τ)} (h : Observe rules H f g) (x : Term Γ σ) :
    Observe rules H (f.app x) (g.app x) := by
  have d := h.map (.app (.var .zero) x.wk)
  change Observe rules H (f.app (x.wk.inst f)) (g.app (x.wk.inst g)) at d
  rwa [Term.drop_wk,Term.drop_wk] at d

theorem Observe.arg (h : Observe rules H x y) (f : Term Γ (σ ⇒ₜ τ)) :
    Observe rules H (f.app x) (f.app y) := by
  have d := h.map (.app f.wk (.var .zero))
  change Observe rules H ((f.wk.inst x).app x) ((f.wk.inst y).app y) at d
  rwa [Term.drop_wk,Term.drop_wk] at d

theorem Observe.of_equation (d : Equation Γ x y rules) : Observe rules H x y := fun q => .defining q d

end Idempotent_Ultrafilters.Higher.Lambda.Low
