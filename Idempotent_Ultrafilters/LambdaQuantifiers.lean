module

public import Idempotent_Ultrafilters.LambdaSatisfaction

/-! # Quantifiers in the term model of a deciding chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Filter

variable {Γ : Ctx} {σ : Ty} {S : Logic} {C : Diagram S} {e : Assignment C.tower Γ} {p : Form (σ :: Γ)}

theorem Assignment.cons_inst {A : Tower} (e : Assignment A Γ) (a : Thread A σ)
    (p : Form (σ :: Γ)) (n : ℕ) :
    (p.subst (Subst.lift (e.atStage n))).inst (a.val n) =
      p.subst (atStage (cons a e) n) := by
  rw [Form.inst, Form.subst_subst]
  congr 1
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact ((e v).val n).drop_wk _

namespace Diagram

theorem holds_ex (a : S.allow σ) : C.Holds e (.ex σ p) ↔
    ∃ a : Thread C.tower σ, C.Holds (Assignment.cons a e) p := by
  constructor
  · intro d
    obtain ⟨n, hn, stable⟩ := (d.and (e.stable_form (.ex σ p))).exists
    obtain ⟨m, h, no | ⟨x, yes⟩⟩ := C.answers a n (p.subst (Subst.lift (e.atStage n)))
    · exact ((C.stage m).safe (S.mp no (C.move h hn))).elim
    change Term (C.tower.ctx m) σ at x
    refine ⟨C.tower.extend x, ?_⟩
    filter_upwards [eventually_ge_atTop m] with k g
    have eq := stable k (h.trans g)
    simp only [Form.subst] at eq
    rw [← Assignment.cons_inst, Tower.extend_val _ x g, ← eq_of_heq (Form.ex.inj eq).2,
      ← C.tower.inc_trans h g, ← lift_comp, ← Form.inst_subst]
    exact C.move g yes
  · rintro ⟨x, d⟩
    filter_upwards [d] with n hn
    rw [← Assignment.cons_inst] at hn
    exact S.witness a (x.val n) hn

theorem holds_all (a : S.allow σ) : C.Holds e (.all σ p) ↔
    ∀ a : Thread C.tower σ, C.Holds (Assignment.cons a e) p := by
  have eq : C.Holds e (.all σ p) ↔ C.Holds e (Form.ex σ p.neg).neg :=
    ⟨fun h => h.mono fun _ d => S.mp (S.right (S.notEx a)) d,
      fun h => h.mono fun _ d => S.mp (S.left (S.notEx a)) d⟩
  simp only [eq, holds_neg, holds_ex a, not_exists, not_not]

end Diagram

namespace Chain

variable {rules : ArithmeticRules} {C : Chain rules} {e : Assignment C.tower Γ}

theorem holds_ex : C.Holds e (.ex σ p) ↔
    ∃ a : Thread C.tower σ, C.Holds (Assignment.cons a e) p :=
  Diagram.holds_ex trivial

theorem holds_all : C.Holds e (.all σ p) ↔
    ∀ a : Thread C.tower σ, C.Holds (Assignment.cons a e) p :=
  Diagram.holds_all trivial

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
