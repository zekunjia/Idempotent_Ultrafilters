module

public import Idempotent_Ultrafilters.LambdaRegions
public import Idempotent_Ultrafilters.LambdaTemplate

/-! # Internal tests for the interpretation of open predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ : Ctx}

namespace Numeric

variable {A : Args C Γ → C.Num → Prop}

theorem along (hu : C.Projects) (X : C.Real) {p : Args C Γ → C.Num} (d : Poly C Γ p) :
    Numeric C Γ fun e => C.Along (p e) X := by
  unfold Frame.Along
  apply Numeric.all hu
  exact (Poly.last.lt d.wk.len).imp
    (Numeric.eq (Poly.read X Poly.last) (d.wk.bit Poly.last))

theorem hits (hu : C.Projects) (X : C.Real) (d : Numeric C (N::Γ) fun e => A e.1 e.2) :
    Numeric C Γ fun e => C.Hits X (A e) := by
  unfold Frame.Hits
  apply Numeric.ex hu
  exact (along hu X Poly.last).and d

theorem up (hu : C.Projects) (d : Numeric C (N::Γ) fun e => A e.1 e.2) :
    Numeric C Γ fun e => C.Up (A e) := by
  unfold Frame.Up
  apply Numeric.all hu
  apply Numeric.all hu
  exact (Poly.last.wk.prefix Poly.last).imp (d.wk.imp d.wk_before)

end Numeric

namespace Binary

variable {O Y : C.Num → C.Num → Prop}

private theorem registers (a : Binary C O) :
    Numeric C [N,N,N] fun e => O e.1.1.2 (C.pair e.1.2 e.2) :=
  a.on Poly.last.wk.wk (Poly.last.wk.pair Poly.last)

theorem up_test (a : Binary C O) (hu : C.Projects) :
    Numeric C [N] fun e => ∀ z, C.Up (fun w => O e.2 (C.pair z w)) := by
  apply Numeric.all hu
  exact Numeric.up hu (Γ := [N,N]) (A := fun e w => O e.1.2 (C.pair e.2 w)) a.registers

theorem matches_test (a : Binary C O) (hu : C.Projects) (y : Binary C Y) (X : C.Real) :
    Numeric C [N] fun e => ∀ z, Y e.2 z ↔ C.Hits X (fun w => O e.2 (C.pair z w)) := by
  apply Numeric.all hu
  exact Numeric.iff y (Numeric.hits hu X (Γ := [N,N])
    (A := fun e w => O e.1.2 (C.pair e.2 w)) a.registers)

end Binary

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
