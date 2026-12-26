module

public import Idempotent_Ultrafilters.NumericalJoined
public import Idempotent_Ultrafilters.LambdaTwins

/-! # Missing ranked tables on an ultrafilter-large input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame} {u : C.Functional}

/-- Complementing the zero set yields a binary real even for a nonbinary input. -/
theorem bit_complement (C : Frame) (X : C.Real) :
    ∃ Y : C.Real, C.Bits Y ∧ ∀ i, C.read Y i = C.zero ↔ C.read X i ≠ C.zero := by
  obtain ⟨Y, val⟩ := C.flip_path C.zero X
  have ev (i) := (val i).trans (ite_eq_right (show ¬ C.LT i C.zero from fun h => h (C.zero_le i)))
  refine ⟨Y, ?_, fun i => by rw [ev, bar_zero]⟩
  intro i
  rw [ev]
  have b := Computes.var C (fun _ => C.read X i) 0
  exact ((b.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).le
    (Computes.zero C _).succ).valid fun z => show 1 - z 0 ≤ 1 from Nat.sub_le _ _

theorem missing (hu : C.Free u) (ht : ¬ C.Truth) (B : C.Real)
    (project : ∀ X : C.Real, (∃ t, C.Ranked (C.joined B X) t) →
      ∃ t, C.Ranked (fun i => C.read X i = C.zero) t)
    (flip : ∀ X Y : C.Real, (∀ i, C.read X i = C.zero ↔ C.read Y i ≠ C.zero) →
      (∃ t, C.Ranked (C.joined B X) t) → ∃ t, C.Ranked (C.joined B Y) t) :
    ∃ X : C.Real, C.Bits X ∧ C.answer u X = C.zero ∧ ¬ ∃ t, C.Ranked (C.joined B X) t := by
  obtain ⟨A, no⟩ := not_forall.mp ht
  obtain ⟨Y, bys, ey⟩ := C.bit_complement A
  obtain ⟨X, bxs, ex⟩ := C.bit_complement Y
  have eq : (fun i => C.read X i = C.zero) = (fun i => C.read A i = C.zero) := by
    funext i
    exact propext ((ex i).trans (not_congr (ey i) |>.trans not_not))
  have absent : ¬ ∃ t, C.Ranked (C.joined B X) t := by
    intro h
    have g := project X h
    rw [eq] at g
    exact no g
  by_cases hy : C.answer u Y = C.zero
  · refine ⟨Y, bys, hy, fun h => absent (flip Y X ?_ h)⟩
    intro i
    exact ((not_congr (ex i)).trans not_not).symm
  · exact ⟨X, bxs, (hu.opposite X Y C.zero (fun i _ => ex i)).mpr hy, absent⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
