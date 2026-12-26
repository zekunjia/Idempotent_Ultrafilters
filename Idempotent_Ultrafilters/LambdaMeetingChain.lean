module

public import Idempotent_Ultrafilters.NumericalRuns
public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.LambdaRegions

/-! # Internal prefix chains and their diagonal bit function -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {f : C.Num → C.Num}

theorem prefix_mono (hu : C.Projects) (fg : Binary C fun i x => f i = x)
    (step : ∀ i, C.Prefix (f i) (f (C.succ i)))
    {i j : C.Num} (h : C.LE i j) : C.Prefix (f i) (f j) := by
  let P (k : C.Num) := C.LE i k → C.Prefix (f i) (f k)
  have d : Numeric C [N] (fun e => P e.2) :=
    ((Poly.const i).le Poly.last).imp
      (by
        apply (Numeric.ex (Γ := [N]) hu (fun v x => f v.2 = x ∧ C.Prefix (f i) x)
          ((fg.on Poly.last.wk Poly.last).and ((Poly.const (f i)).prefix Poly.last))).congr
        intro v
        simp)
  have z : P C.zero := fun e => by rw [e.zero]; exact C.prefix_refl _
  have s (k) (ih : P k) : P (C.succ k) := by
    intro e
    rcases C.le_succ_split i k e with b|b
    · exact (ih b).trans (step k)
    · rw [b]
      exact C.prefix_refl _
  exact Numeric.induct (P := P) d z s j h

theorem prefix_diagonal (hu : C.Projects) (fg : Binary C fun i x => f i = x)
    (step : ∀ i, C.Prefix (f i) (f (C.succ i)))
    (long : ∀ i, C.LT i (C.len (f (C.succ i)))) :
    ∃ X : C.Real, C.Bits X ∧ ∀ j, C.Along (f j) X := by
  let bitAt (i : C.Num) := C.bit (f (C.succ i)) i
  have d : Numeric C [N] (fun e => bitAt e.2 = C.zero) := by
    apply (Numeric.ex (Γ := [N]) hu (fun v x => f (C.succ v.2) = x ∧ C.bit x v.2 = C.zero)
      ((fg.on Poly.last.wk.succ Poly.last).and
        (Numeric.zero (Poly.last.bit Poly.last.wk)))).congr
    intro v
    simp [bitAt]
  obtain ⟨X,b,hx⟩ := Numeric.bits (P := fun i => bitAt i = C.zero) d
  refine ⟨X,b,fun j i hi => ?_⟩
  · rw [bits_eq (b i) (C.bit_le _ _) (hx i)]
    rcases C.le_total (C.succ i) j with e|e
    · exact ((C.prefix_iff _ _).mp (prefix_mono hu fg step e)).2 i (long i)
    · exact (((C.prefix_iff _ _).mp (prefix_mono hu fg step e)).2 i hi).symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
