module

public import Idempotent_Ultrafilters.LambdaRegions
public import Idempotent_Ultrafilters.LambdaIteration

/-! # Bounded numerical comprehension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

theorem sign_bound (C : Frame indexed) (x : C.Num) :
    C.LE (C.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) x) (C.succ C.zero) := by
  cases indexed with
  | false => exact (C.localRules rfl).minBound x C.zero C.zero C.zero
  | true =>
    have v := Frame.Computes.var C (fun _ => x) 0
    exact ((v.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1))).le
      (Frame.Computes.zero C _).succ).valid fun _ => min_le_right _ _

/-- Numerical comprehension with values bounded by one, preserving zero
as the truth value. -/
theorem Numeric.bits {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2) :
    ∃ t : C.Real, C.Bits t ∧ ∀ i, C.read t i = C.zero ↔ P i := by
  obtain ⟨f,hf⟩ := d.abstract
  have h : Primrec (fun n : ℕ => min n 1) :=
    Primrec.nat_min.comp Primrec.id (Primrec.const 1)
  obtain ⟨t,ht⟩ := Poly.to_function (C := C)
    (f := fun i => C.unary h (C.read f i)) ((Poly.read f Poly.last).unary h)
  refine ⟨t,?_,fun i => ?_⟩
  · intro i
    rw [ht]
    exact C.sign_bound _
  · rw [ht]
    exact (C.min_one _).trans (hf i)

theorem bits_eq {a b : C.Num} (ha : C.LE a (C.succ C.zero))
    (hb : C.LE b (C.succ C.zero)) (h : a = C.zero ↔ b = C.zero) : a = b := by
  rcases C.le_succ_split a _ ha with e|e
  · exact e.zero.trans (h.mp e.zero).symm
  rcases C.le_succ_split b _ hb with f|f
  · exact (h.mpr f.zero).trans f.zero.symm
  exact e.trans f.symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
