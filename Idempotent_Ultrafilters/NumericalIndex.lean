module

public import Idempotent_Ultrafilters.JumpMachine
public import Idempotent_Ultrafilters.NumericalFrame

/-! # Numerical program specialization -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame} {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal.Jump Denumerable Nat.Partrec

def indexNat (c a : ℕ) := index (ofNat Code c) a

theorem indexNat_pr : Primrec₂ indexNat :=
  (index_primrec.comp ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd).to₂

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
