module

public import Idempotent_Ultrafilters.LambdaRankedBase
public import Idempotent_Ultrafilters.LambdaMuxCases
public import Idempotent_Ultrafilters.LambdaIteration

/-! # The base predicate at every internal rank -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal.Truth (Program)
open Internal.Jump.Prefix Encodable

variable {C : Frame} {Γ : Ctx}

theorem tag_eq9 (C : Frame) (z : C.Num) :
    C.unary tag_pr (C.pair (C.numeral (encode ([] : Program))) z) = C.numeral 9 := by
  let y := fun _ : ℕ => z
  have a := (Computes.num C y (encode ([] : Program))).binary
    (Computes.var C y 0) Primrec₂.natPair
  apply ((a.unary tag_pr).eq (Computes.num C y 9)).valid
  intro x
  change tag (addr [] (x 0)) = 9
  simp [tag,tape_addr]

/-- The empty program preserves the base predicate even at nonstandard ranks.
The induction formula uses only columns of the table, not an internal code
for the predicate. -/
theorem Ranked.empty {B : C.Num → Prop} {t : C.Real} (h : C.Ranked B t) (r z : C.Num) :
    C.column t r (C.pair (C.numeral (encode ([] : Program))) z) ↔ B z := by
  let a := C.pair (C.numeral (encode ([] : Program))) z
  have d : Numeric C [N] (fun e => C.column t e.2 a ↔ C.column t C.zero a) :=
    (Numeric.column t Poly.last (.const a)).iff (Numeric.column t (.const C.zero) (.const a))
  have stable : ∀ i, C.column t i a ↔ C.column t C.zero a := by
    apply Numeric.induct (P := fun i => C.column t i a ↔ C.column t C.zero a) d Iff.rfl
    intro i ih
    exact (h.2 i a).trans ((C.jump_step _ a).trans ((C.branch9 _ a (C.tag_eq9 z)).trans ih))
  refine (stable r).trans ((h.1 a).trans ?_)
  exact iff_of_eq (congrArg B (C.right_pair _ z))


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
