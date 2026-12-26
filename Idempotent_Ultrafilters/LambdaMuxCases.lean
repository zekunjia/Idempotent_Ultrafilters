module

public import Idempotent_Ultrafilters.SatLaws
public import Idempotent_Ultrafilters.LambdaMux

/-! # Specializing the prefix evaluator at the standard instruction tags -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal.Jump.Prefix

variable (C : Frame) (Y : C.Num → Prop) (z : C.Num)

theorem branch0 (h : C.unary tag_pr z = C.numeral 0) :
    C.Branch Y z ↔ C.unary s_pr z = C.unary t_pr z := by
  simp [Branch,h]

theorem branch1 (h : C.unary tag_pr z = C.numeral 1) :
    C.Branch Y z ↔ C.LT (C.unary s_pr z) (C.unary t_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch2 (h : C.unary tag_pr z = C.numeral 2) :
    C.Branch Y z ↔ Y (C.unary probeAddr_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch3 (h : C.unary tag_pr z = C.numeral 3) :
    C.Branch Y z ↔ (Y (C.unary probeAddr_pr z) ↔ C.left (C.unary output_pr z) = C.zero) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch4 (h : C.unary tag_pr z = C.numeral 4) :
    C.Branch Y z ↔ Y (C.unary probeAddr_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch5 (h : C.unary tag_pr z = C.numeral 5) :
    C.Branch Y z ↔ ¬ Y (C.unary subAddr_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch6 (h : C.unary tag_pr z = C.numeral 6) :
    C.Branch Y z ↔ Y (C.unary subAddr_pr z) ∧ Y (C.unary nextAddr_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch7 (h : C.unary tag_pr z = C.numeral 7) :
    C.Branch Y z ↔ ∃ m, Y (C.binary quantAddr_pr z m) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch8 (h : C.unary tag_pr z = C.numeral 8) :
    C.Branch Y z ↔ Y (C.unary atAddr_pr z) := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

theorem branch9 (h : C.unary tag_pr z = C.numeral 9) :
    C.Branch Y z ↔ Y z := by
  simp [Branch,h,C.numeral_injective.eq_iff,-numeral_zero]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
