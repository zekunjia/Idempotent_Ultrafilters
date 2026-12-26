module

public import Idempotent_Ultrafilters.NumericalSwitch

/-! # Finite trace generation for one simultaneous update -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

open scoped Classical
open Internal.Jump.Verification

variable (C)

def refuse := C.traceTwo C.zero C.zero 0 1

/-- The certificate w is used only for an existential formula. All other
instructions make at most two queries independent of the certificate. -/
noncomputable def emit (loc : C.Num → C.Num) (z w : C.Num) : C.Num :=
  let tag := C.left (C.left (C.right z))
  let t := C.right (C.left (C.right z))
  let s := C.right (C.right z)
  let l := C.tv s (C.left t)
  let r := C.tv s (C.right t)
  if C.left z = C.zero then C.traceOne (loc z) 1
  else if tag = C.numeral 0 then
    if l = r then C.traceEmpty else C.refuse
  else if tag = C.numeral 1 then
    if C.LT l r then C.traceEmpty else C.refuse
  else if tag = C.numeral 3 then C.traceOne (loc (C.cell t s)) 0
  else if tag = C.numeral 4 then
    C.traceTwo (loc (C.cell (C.left t) s)) (loc (C.cell (C.right t) s)) 1 1
  else if tag = C.numeral 5 then
    C.traceOne (loc (C.cell (C.right t) (C.put s (C.left t) w))) 1
  else C.traceOne (loc (C.oracle (C.tv s t))) 1

variable [C.ShortTraces]

theorem refuse_false (Y : C.Num → Prop) : ¬ C.jump Y traceTest C.refuse := by
  simp [refuse,trace_pair_mixed]

theorem emit_iff (Y : C.Num → Prop) (loc : C.Num → C.Num) (z : C.Num) :
    (∃ w, C.jump Y traceTest (C.emit loc z w)) ↔ C.update.eval (Y ∘ loc) z := by
  have : Nonempty C.Num := ⟨C.zero⟩
  simp only [emit,update,Op.eval_branch,Op.eval,Function.comp_apply,left_pair,right_pair]
  split_ifs <;> simp_all [trace_one_yes,trace_one_no,trace_pair_yes,trace_nil,refuse_false]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
