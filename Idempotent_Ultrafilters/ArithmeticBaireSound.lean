module

public import Idempotent_Ultrafilters.ArithmeticBaireFormula

/-! # Transporting the tested formula past all three set witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

variable (a b d X : Thread C.tower R) (i : Thread C.tower N)
  (p : Form (N::R::Γ))

theorem holds_insert :
    C.Holds (Assignment.cons i (Assignment.cons X (Assignment.cons d
      (Assignment.cons b (Assignment.cons a e))))) (p.subst insert) ↔
      C.Holds (input e (embed C i) (embed C X)) p := by
  rw [holds_subst]
  apply holds_congr
  intro σ x
  cases x with
  | zero => exact (embed_repr C _).symm
  | succ x => cases x with
    | zero => exact (embed_repr C _).symm
    | succ x => rfl

include v in
theorem holds_sound :
    C.Holds (Assignment.cons d (Assignment.cons b (Assignment.cons a e))) (sound p) ↔
    ∀ x, v.model.Bits x → (∀ j, v.model.Hits x (v.model.column (embed C d) j)) → ∀ j,
      (v.model.Hits x (v.model.column (embed C a) j) → C.Holds (input e j x) p) ∧
      (v.model.Hits x (v.model.column (embed C b) j) → ¬ C.Holds (input e j x) p) := by
  rw [sound,holds_all,(embed_surjective C R).forall]
  apply forall_congr'
  intro x
  rw [holds_imp,holds_imp,v.holds_isSet,holds_all,holds_all]
  apply imp_congr Iff.rfl
  apply imp_congr
  · rw [(embed_surjective C N).forall]
    apply forall_congr'
    intro n
    rw [holds_hits v,val_wk,val_wk]
    rfl
  · rw [(embed_surjective C N).forall]
    apply forall_congr'
    intro n
    simp only [holds_and,holds_imp,holds_neg,holds_hits v,val_wk,holds_insert]
    rfl

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
