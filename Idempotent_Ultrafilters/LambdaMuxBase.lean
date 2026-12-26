module

public import Idempotent_Ultrafilters.JumpPrefix
public import Idempotent_Ultrafilters.LambdaRegister

/-! # Branches and operand addresses of the prefix evaluator -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

namespace Internal.Jump.Prefix

def probeAddr (z : ℕ) := addr [] (output z)
def subAddr (z : ℕ) := addr (body z) (arg z)
def nextAddr (z : ℕ) := addr (second z) (arg z)
def quantAddr (z m : ℕ) := addr (body z) (Nat.pair (arg z) m)
def atAddr (z : ℕ) := addr (body z) (output z)

theorem probeAddr_pr : Primrec probeAddr := addr_pr.comp (Primrec.const []) output_pr
theorem subAddr_pr : Primrec subAddr := addr_pr.comp body_pr arg_pr
theorem nextAddr_pr : Primrec nextAddr := addr_pr.comp second_pr arg_pr
theorem quantAddr_pr : Primrec₂ quantAddr :=
  (addr_pr.comp (body_pr.comp Primrec.fst) (Primrec₂.natPair.comp
    (arg_pr.comp Primrec.fst) Primrec.snd)).to₂
theorem atAddr_pr : Primrec atAddr := addr_pr.comp body_pr output_pr

end Internal.Jump.Prefix

namespace Lambda.Henkin.Frame

open Internal.Jump.Prefix
open scoped Classical

def Branch (C : Frame) (Y : C.Num → Prop) (z : C.Num) : Prop :=
  if C.unary tag_pr z = C.numeral 0 then C.unary s_pr z = C.unary t_pr z
  else if C.unary tag_pr z = C.numeral 1 then C.LT (C.unary s_pr z) (C.unary t_pr z)
  else if C.unary tag_pr z = C.numeral 2 then Y (C.unary probeAddr_pr z)
  else if C.unary tag_pr z = C.numeral 3 then
    (Y (C.unary probeAddr_pr z) ↔ C.left (C.unary output_pr z) = C.zero)
  else if C.unary tag_pr z = C.numeral 4 then Y (C.unary probeAddr_pr z)
  else if C.unary tag_pr z = C.numeral 5 then ¬ Y (C.unary subAddr_pr z)
  else if C.unary tag_pr z = C.numeral 6 then
    Y (C.unary subAddr_pr z) ∧ Y (C.unary nextAddr_pr z)
  else if C.unary tag_pr z = C.numeral 7 then ∃ m, Y (C.binary quantAddr_pr z m)
  else if C.unary tag_pr z = C.numeral 8 then Y (C.unary atAddr_pr z)
  else Y z

end Lambda.Henkin.Frame

end Idempotent_Ultrafilters.Higher
