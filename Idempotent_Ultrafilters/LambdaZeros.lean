module

public import Idempotent_Ultrafilters.LambdaPureLift
public import Idempotent_Ultrafilters.LambdaNumber

/-! # Positivity in lambda chains from quantifier-free induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

open Search

variable (C : Chain)

theorem positive (x : C.Num) (hx : x ≠ C.zero) :
    C.binary Primrec.nat_min x (C.succ C.zero) = C.succ C.zero := by
  obtain ⟨t,rfl⟩ := embed_surjective C N x
  let e : Assignment C.tower [N] :=
    Assignment.cons t (fun v => nomatch v : Assignment C.tower [])
  let n : Term [N] N := .var .zero
  have d : Proves [(isZero n).neg] (.eq (imin n one) one) := Search.positive first
  have p : C.Holds e (isZero n).neg := holds_neg.mpr (fun a => hx (holds_eq.mp a))
  have b := holds_eq.mp (proof (e := e) d (by simpa only [List.mem_singleton,forall_eq] using p))
  unfold imin mn one at b
  rw [val_app,val_app,val_bin,val_succ,val_zero] at b
  exact b

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
