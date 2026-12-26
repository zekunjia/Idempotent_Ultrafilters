module

public import Idempotent_Ultrafilters.LambdaLowSeen

/-! # The extensional part of a diagram with only three quantified sorts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

/-- Higher objects need not be present as quantified objects of the
diagram. Use its threads as representatives, restricting to those
respecting extensional equality of their arguments. -/
def Link (C : Diagram (logic rules)) : (t : Ty) → Thread C.tower t → Thread C.tower t → Prop
  | .N, a, b => Seen C a b
  | .arr σ τ, f, g => ∀ x y, Link C σ x y → Link C τ (f.app x) (g.app y)

namespace Link

variable {x y z : Thread C.tower σ}

theorem app {f g : Thread C.tower (σ ⇒ₜ τ)} (h : Link C _ f g)
    (d : Link C _ x y) : Link C τ (f.app x) (g.app y) := by
  rw [Link] at h
  exact h x y d

theorem properties (C : Diagram (logic rules)) (σ : Ty) :
    (∀ {x y}, Link C σ x y → Link C σ y x) ∧
    ∀ {x y z}, Link C σ x y → Link C σ y z → Link C σ x z := by
  induction σ with
  | N =>
    simp only [Link]
    exact ⟨fun h => h.symm,fun h d => h.trans d⟩
  | arr σ τ a b =>
    constructor
    · intro x y h
      rw [Link]
      exact fun i j d => b.1 (h.app (a.1 d))
    · intro x y z h d
      rw [Link]
      exact fun i j k => b.2 (h.app k) (d.app (a.2 (a.1 k) k))

theorem symm (h : Link C σ x y) : Link C σ y x := (properties C σ).1 h
theorem trans (h : Link C σ x y) (g : Link C σ y z) : Link C σ x z :=
  (properties C σ).2 h g

theorem left (h : Link C σ x y) : Link C σ x x := h.trans h.symm
theorem right (h : Link C σ x y) : Link C σ y y := h.symm.trans h

theorem change_left (h : Link C σ x y) (d : Seen C z x) : Link C σ z y := by
  induction σ with
  | N =>
    rw [Link] at h ⊢
    exact d.trans h
  | arr σ τ _ ih =>
    rw [Link]
    exact fun i j k => ih (h.app k) (d.fn i)

theorem change_right (h : Link C σ x y) (d : Seen C y z) : Link C σ x z :=
  (h.symm.change_left d.symm).symm

end Link

def Related (C : Diagram (logic rules)) (e f : Assignment C.tower Γ) :=
  ∀ {t} (v : Var Γ t), Link C t (e v) (f v)

theorem Related.cons {e f : Assignment C.tower Γ} (a : Related C e f)
    {x y : Thread C.tower σ} (b : Link C σ x y) :
    Related C (Assignment.cons x e) (Assignment.cons y f) := by
  intro t v
  cases v with
  | zero => exact b
  | succ v => exact a v

end Idempotent_Ultrafilters.Higher.Lambda.Low
