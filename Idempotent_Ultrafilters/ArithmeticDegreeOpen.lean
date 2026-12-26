module

public import Idempotent_Ultrafilters.ArithmeticDegreeWords

/-! # Degree-two syntax for upward closure, density and disjointness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

def upwards (t : Term Γ R) : Form Γ :=
  let i : Term (N::N::N::Γ) N := .var (.there (.there .here))
  let p : Term (N::N::N::Γ) N := .var (.there .here)
  let q : Term (N::N::N::Γ) N := .var .here
  let T : Term (N::N::N::Γ) R := t.wk.wk.wk
  .all N (.all N (.all N ((initial p q).imp ((lookup T i p).imp (lookup T i q)))))

def dense (a b : Term Γ R) : Form Γ :=
  let i : Term (N::N::N::Γ) N := .var (.there (.there .here))
  let p : Term (N::N::N::Γ) N := .var (.there .here)
  let q : Term (N::N::N::Γ) N := .var .here
  .all N (.all N (.ex N ((initial p q).and
    ((lookup a.wk.wk.wk i q).or (lookup b.wk.wk.wk i q)))))

def separate (a b : Term Γ R) : Form Γ :=
  let i : Term (N::N::Γ) N := .var (.there .here)
  let p : Term (N::N::Γ) N := .var .here
  .all N (.all N ((lookup a.wk.wk i p).imp (lookup b.wk.wk i p).neg))


variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v

theorem holds_upwards (t : Term Γ R) : C.Holds e (upwards t) ↔
    ∀ i, v.model.Up (v.model.column (C.val e t) i) := by
  erw [upwards,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  erw [holds_all,Frame.Up,v.numbers.forall]
  apply forall_congr'
  intro p
  erw [holds_all,v.numbers.forall]
  apply forall_congr'
  intro q
  simp only [holds_imp,holds_initial v,v.holds_lookup,val_wk]
  rfl

theorem holds_dense (a b : Term Γ R) : C.Holds e (dense a b) ↔
    ∀ i, v.model.Dense fun q =>
      v.model.column (C.val e a) i q ∨ v.model.column (C.val e b) i q := by
  erw [dense,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  erw [holds_all,Frame.Dense,v.numbers.forall]
  apply forall_congr'
  intro p
  erw [holds_ex,v.numbers.exists]
  apply exists_congr
  intro q
  simp only [holds_and,holds_or,holds_initial v,v.holds_lookup,val_wk]
  rfl

theorem holds_separate (a b : Term Γ R) : C.Holds e (separate a b) ↔
    ∀ i p, v.model.column (C.val e a) i p → ¬ v.model.column (C.val e b) i p := by
  erw [separate,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  erw [holds_all,v.numbers.forall]
  apply forall_congr'
  intro p
  simp only [holds_imp,holds_neg,v.holds_lookup,val_wk]
  rfl


end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
