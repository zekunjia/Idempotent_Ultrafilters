module

public import Idempotent_Ultrafilters.LambdaBetaNat
public import Idempotent_Ultrafilters.LambdaRegister

/-! # Internal initial segments of primitive recursive sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

theorem beta_sequence (C : Frame) {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (a n : C.Num) :
    ∃ b : C.Num, ∀ i, C.LT i (C.succ n) → C.binary Beta.get_pr b i = C.binary h a i := by
  obtain ⟨g, hg, spec⟩ := Beta.sequence h
  refine ⟨C.binary hg a n, fun i => ?_⟩
  have x := Computes.var C (args3 a n i)
  have code := (x 0).binary (x 1) hg
  have eq := (code.binary (x 2) Beta.get_pr).eq ((x 0).binary (x 2) h)
  exact (((x 2).lt (x 1).succ).imp eq).valid
    fun y hi => spec (y 0) (y 1) (y 2) (Nat.le_of_lt_succ hi)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
