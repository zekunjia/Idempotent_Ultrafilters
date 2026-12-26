module

public import Idempotent_Ultrafilters.SatMixBase
public import Idempotent_Ultrafilters.LambdaOpenAtoms
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Approximation of a joined oracle -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C)

theorem joined_numeric (B X : C.Real) :
    Numeric C [N] fun e => C.joined B X e.2 := by
  have i : Poly C [N] (fun e => (e.2 : C.Num)) := Poly.last
  have pair := (Poly.read B i.right).pair (Poly.read X i.right)
  exact ⟨_, pair.binary Search.pickPrim i.left, fun _ => C.pick_zero_iff _ _ _⟩

theorem joined_approx (B : C.Real) : C.Approx fun n X => C.joined B X n := by
  have bit := Approx.read (C := C) (x := C.right) (y := fun _ => C.zero)
    Poly.last.right (Poly.const C.zero)
  obtain ⟨O, D, o, up, d, u, den, e⟩ := bit
  let A := fun n w => (C.left n = C.zero ∧ C.read B (C.right n) = C.zero) ∨
    (C.left n ≠ C.zero ∧ O n w)
  refine ⟨A, D, ?_, ?_, d, u, den, ?_⟩
  · have i : Poly C [N,N] (fun e => (e.1.2 : C.Num)) := Poly.last.wk
    have k := Numeric.zero i.left
    exact (k.and (Numeric.zero (Poly.read B i.right))).or (k.neg.and o)
  · exact fun n _ _ h => Or.imp id (And.imp_right (up n h))
  · intro X bx m n
    change C.joined B X n ↔ C.Hits X (A n)
    have read : C.read X (C.right n) = C.zero ↔ C.Hits X (O n) := e X bx m n
    rw [joined, read]
    constructor
    · rintro (h | ⟨g, w, a, b⟩)
      · obtain ⟨w, hw, _⟩ := m n
        exact ⟨w, hw, Or.inl h⟩
      · exact ⟨w, a, Or.inr ⟨g, b⟩⟩
    · rintro ⟨w, a, h | ⟨g, b⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨g, w, a, b⟩


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
