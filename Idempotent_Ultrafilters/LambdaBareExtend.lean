module

public import Idempotent_Ultrafilters.LambdaBareDense

/-! # Uniformly choosing a longer prefix in a dense set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

variable {A : C.Num → C.Num → Prop}

theorem lengthen (p i : C.Num) : ∃ q, C.Grows p q ∧ C.Lt i (C.fst q) := by
  refine ⟨C.block (C.line p) (C.plus (C.fst p) (C.succ i)),
    (C.fits_line p).longer (C.binary_line p) ⟨_,rfl⟩,?_⟩
  rw [size_block]
  exact ⟨_,C.plus_comm ..⟩

namespace Requirements

variable (d : C.Requirements A)

def step (C : Chain .recursion) [C.Selects] (A : C.Num → C.Num → Prop) (i p : C.Num) :=
  C.pick fun q => C.Grows p q ∧ C.Lt i (C.fst q) ∧ A i q

include d

theorem step_test {i p : Args C Γ → C.Num} (hi : Poly C Γ i) (hp : Poly C Γ p) :
    Checkable C (N::Γ) fun v =>
      C.Grows (p v.1) v.2 ∧ C.Lt (i v.1) (C.fst v.2) ∧ A (i v.1) v.2 :=
  (hp.wk.grows Poly.last).and ((hi.wk.lt Poly.last.fst).and (d.test hi.wk Poly.last))

theorem step_poly {i p : Args C Γ → C.Num} (hi : Poly C Γ i) (hp : Poly C Γ p) :
    Poly C Γ fun v => step C A (i v) (p v) :=
  Checkable.pick (P := fun v q => C.Grows (p v) q ∧ C.Lt (i v) (C.fst q) ∧ A (i v) q)
    (d.step_test hi hp)

theorem step_spec (i p : C.Num) :
    C.Grows p (step C A i p) ∧ C.Lt i (C.fst (step C A i p)) ∧ A i (step C A i p) := by
  apply Checkable.pick_spec (p := fun q => C.Grows p q ∧ C.Lt i (C.fst q) ∧ A i q)
    (d.step_test (Γ := []) (.const i) (.const p))
  obtain ⟨q,h,g⟩ := lengthen p i
  obtain ⟨r,e,a⟩ := d.dense i q
  exact ⟨r,h.trans e,g.trans_le e.1,a⟩

end Requirements
end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
