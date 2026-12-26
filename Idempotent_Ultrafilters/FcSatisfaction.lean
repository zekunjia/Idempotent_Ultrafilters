module

public import Idempotent_Ultrafilters.FcChain
public import Idempotent_Ultrafilters.FcAssignment

/-! # Propositional semantics along a chain of combinator theories -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter

namespace Chain

variable (C : Chain rules)

def Holds (e : Assignment C.tower Γ) (p : Form Γ) :=
  ∀ᶠ n in atTop, C.At n (p.subst (e.atStage n))

variable {C} {e : Assignment C.tower Γ} {p q : Form Γ}

theorem Holds.neg (h : C.Holds e p.neg) : ¬ C.Holds e p := by
  intro g
  obtain ⟨n,a,b⟩ := (h.and g).exists
  exact (C.stage n).safe (.mp a b)

theorem decision (e : Assignment C.tower Γ) (p : Form Γ) :
    C.Holds e p ∨ C.Holds e p.neg := by
  obtain ⟨n,s⟩ := (e.stable_form p).exists
  obtain ⟨m,h,a|a⟩ := C.decides n (p.subst (e.atStage n))
  · left
    filter_upwards [eventually_ge_atTop m] with k g
    rw [← s k (h.trans g),← C.tower.inc_trans h g,← Suffix.form_trans]
    exact C.move g a
  · right
    filter_upwards [eventually_ge_atTop m] with k g
    change C.At k (p.subst (e.atStage k)).neg
    rw [← s k (h.trans g),← C.tower.inc_trans h g,← Suffix.form_trans]
    exact C.move g (p := ((p.subst (e.atStage n)).subst (C.tower.inc h).sub).neg) a

theorem holds_bot : ¬ C.Holds e .bot := by
  intro h
  obtain ⟨n,d⟩ := h.exists
  exact (C.stage n).safe d

theorem holds_neg : C.Holds e p.neg ↔ ¬ C.Holds e p :=
  ⟨Holds.neg,fun h => (decision e p).resolve_left h⟩

theorem holds_imp : C.Holds e (.imp p q) ↔ (C.Holds e p → C.Holds e q) := by
  constructor
  · exact fun h g => (h.and g).mono fun _ a => Proof.mp a.1 a.2
  · intro a
    rcases decision e p with d|d
    · exact (a d).mono fun _ h => Proof.intro h.add
    exact d.mono fun _ h => Proof.intro (explode (Proof.mp h.add first))

theorem holds_and : C.Holds e (.and p q) ↔ C.Holds e p ∧ C.Holds e q :=
  ⟨fun h => ⟨h.mono fun _ a => Proof.left a,h.mono fun _ a => Proof.right a⟩,
    fun h => (h.1.and h.2).mono fun _ a => Proof.conj a.1 a.2⟩

end Chain

end Idempotent_Ultrafilters.Higher.Fc.Henkin
