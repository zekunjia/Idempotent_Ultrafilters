module

public import Idempotent_Ultrafilters.WeakBaireCombiner

/-! # Packing the code family into a single internal binary real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false}

def field (C : Frame false) (Y : C.Real) (k : ℕ) (i w : C.Num) :=
  C.read Y (C.pair (C.numeral k) (C.pair i w)) = C.zero

/-- Each output digit is literally the selected digit of the same binary
table. The three tracks use tags 0, 1, 2 and a common pairing convention. -/
theorem Represents.family {d : Weak C} {p : PRCode 1} {B T : C.Real}
    (e : d.Represents p B T) (b : C.Bits T) :
    ∃ Y, C.Bits Y ∧ (∀ i, C.read Y i = C.read T (d.M.unary p i)) ∧
      ThreeTrack B (field C Y 0) (field C Y 1) (field C Y 2) := by
  obtain ⟨a,ha⟩ := d.captured (PRCode.Model.Computed.id.unary p)
  obtain ⟨Y,hy⟩ := C.compose T a
  have y (i) : C.read Y i = C.read T (d.M.unary p i) :=
    (hy i).trans (congrArg (C.read T) (ha i))
  have bit (i) : C.LE (C.read Y i) (C.succ C.zero) := y i ▸ b _
  have eq (k) : field C Y k = d.channel p T k := by
    funext i w
    unfold field channel
    rw [y]
  exact ⟨Y,bit,y,by simpa only [eq] using! e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
