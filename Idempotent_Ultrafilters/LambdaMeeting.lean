module

public import Idempotent_Ultrafilters.LambdaMeetingChain

/-! # Meeting an internally indexed family of dense open requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed}

theorem meet (hu : C.Projects) (a : C.Num) {D : C.Num → C.Num → Prop} (d : Binary C D)
    (up : ∀ i, C.Up (D i)) (den : ∀ i, C.Dense (D i)) :
    ∃ X : C.Real, C.Bits X ∧ C.Along a X ∧ ∀ i, C.Hits X (D i) := by
  let P (i p q : C.Num) := C.Prefix p q ∧ D i q ∧ C.LT i (C.len q)
  have test : Numeric C [N,N,N] fun e => P e.1.1.2 e.1.2 e.2 := by
    have i : Poly C [N,N,N] (fun e => e.1.1.2) := Poly.last.wk.wk
    exact (Poly.last.wk.prefix Poly.last).and
      ((d.on i Poly.last).and (i.lt Poly.last.len))
  have total (i p) : ∃ q, P i p q := by
    obtain ⟨s,hs,ok⟩ := den i p
    obtain ⟨ext,bound⟩ := C.extend_spec s i
    exact ⟨_,hs.trans ext,up i ext ok,bound⟩
  obtain ⟨f,fg,hz,step⟩ := iterate_graph hu a (Q := P) test total
  obtain ⟨X,bits,along⟩ := prefix_diagonal (f := f) hu fg (fun i => (step i).1)
    (fun i => (step i).2.2)
  exact ⟨X,bits,hz ▸ along C.zero,fun i => ⟨_,along (C.succ i),(step i).2.1⟩⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
