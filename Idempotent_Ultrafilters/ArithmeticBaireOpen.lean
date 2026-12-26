module

public import Idempotent_Ultrafilters.ArithmeticBaireWords

/-! # Open, dense and incompatible tracks in the object language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def upwards (t : Term Γ R) : Form Γ :=
  let i : Term (N::N::N::Γ) N := .var (.succ (.succ .zero))
  let p : Term (N::N::N::Γ) N := .var (.succ .zero)
  let q : Term (N::N::N::Γ) N := .var .zero
  let T : Term (N::N::N::Γ) R := t.wk.wk.wk
  .all N (.all N (.all N ((initial p q).imp ((lookup T i p).imp (lookup T i q)))))

def dense (a b : Term Γ R) : Form Γ :=
  let i : Term (N::N::N::Γ) N := .var (.succ (.succ .zero))
  let p : Term (N::N::N::Γ) N := .var (.succ .zero)
  let q : Term (N::N::N::Γ) N := .var .zero
  .all N (.all N (.ex N ((initial p q).and
    ((lookup a.wk.wk.wk i q).or (lookup b.wk.wk.wk i q)))))

def separate (a b : Term Γ R) : Form Γ :=
  let i : Term (N::N::Γ) N := .var (.succ .zero)
  let p : Term (N::N::Γ) N := .var .zero
  .all N (.all N ((lookup a.wk.wk i p).imp (lookup b.wk.wk i p).neg))


variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v

theorem holds_upwards (t : Term Γ R) : C.Holds e (upwards t) ↔
    ∀ i, v.model.Up (v.model.column (C.val e t) i) := by
  rw [upwards,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_all,Frame.Up,(embed_surjective C N).forall]
  apply forall_congr'
  intro p
  rw [holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro q
  simp only [holds_imp,holds_initial v,v.holds_lookup,val_wk]
  rfl

theorem holds_dense (a b : Term Γ R) : C.Holds e (dense a b) ↔
    ∀ i, v.model.Dense fun q =>
      v.model.column (C.val e a) i q ∨ v.model.column (C.val e b) i q := by
  rw [dense,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_all,Frame.Dense,(embed_surjective C N).forall]
  apply forall_congr'
  intro p
  rw [holds_ex,(embed_surjective C N).exists]
  apply exists_congr
  intro q
  simp only [holds_and,holds_or,holds_initial v,v.holds_lookup,val_wk]
  rfl

theorem holds_separate (a b : Term Γ R) : C.Holds e (separate a b) ↔
    ∀ i p, v.model.column (C.val e a) i p → ¬ v.model.column (C.val e b) i p := by
  rw [separate,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro p
  simp only [holds_imp,holds_neg,v.holds_lookup,val_wk]
  rfl

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
