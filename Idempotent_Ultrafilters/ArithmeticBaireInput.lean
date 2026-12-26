module

public import Idempotent_Ultrafilters.ArithmeticBaireRealize
public import Idempotent_Ultrafilters.LambdaArApprox

/-! # Arithmetic codes with an arbitrary context of parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v

theorem reads : ReadsIn v (input e) := by
  constructor
  · intro x
    cases x with
    | zero => exact (Frame.Readable.fixed (C := v.model) (x := fun i => i)
        Frame.Poly.last).congr fun _ _ => (embed_repr C _).symm
    | succ y =>
      cases y with
      | succ z => exact Frame.Readable.fixed (C := v.model) (x := fun _ => embed C (e z)) (.const _)
  · intro x
    cases x with
    | succ y =>
      cases y with
      | zero => exact Or.inl fun _ X => embed_repr C X
      | succ z => exact Or.inr ⟨embed C (e z),fun _ _ => rfl⟩

theorem fixed (hp : v.model.Projects) {p : Form (N::R::Γ)} (a : Arithmetic p) :
    C.Holds e (statement p) :=
  realize v e ((a.approx_in hp (reads v e)).baire hp)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
