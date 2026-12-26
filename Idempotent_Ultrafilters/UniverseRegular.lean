module

public import Idempotent_Ultrafilters.UniverseBits

/-! # Definability of the regularized occurrence predicate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bits

open ForcingName

variable {M : Set V} {k : ℕ} {t : V} {a : Env k → Set ℕ} {i : Env k → ℕ}

/-- Occurrences of a positive bit are dense below the given reservoir. -/
def Regular (M : Set V) (t : V) (n : ℕ) (A : Set ℕ) :=
  ∀ B ∈ reals M, B.Infinite → (B \ A).Finite →
    ∃ C ∈ reals M, C.Infinite ∧ (C \ B).Finite ∧ Says M t n C

theorem regular_def (h : TransitiveZF M) (ht : t ∈ M) (hi : Number M i) (ha : RealTerm M a) :
    Definable M fun v => Regular M t (i v) (a v) := by
  unfold Regular
  apply FilterTest.forallReal h
  have b := (first M k).toReal h
  apply (infinite_def h b).imp
  apply (almost_def h b ha.weaken).imp
  apply exReal h
  have c := (first M (k+1)).toReal h
  exact (infinite_def h c).and ((almost_def h c b.weaken).and (says_def h ht hi.lift.lift c))

theorem regular_iff (M : Set V) (t : V) (n : ℕ) (p : Reservoir M) :
    Regular M t n p.val ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ b : Reservoir M,
      r ≤ b ∧ ZFSet.pair (nat n) (real b.val) ∈ t := by
  constructor
  · intro e q hq
    obtain ⟨C,hc,hi,hle,B,hb,hj,he,hbit⟩ := e _ q.mem q.inf hq
    exact ⟨⟨C,hc,hi⟩,hle,⟨B,hb,hj⟩,he,hbit⟩
  · intro e B hb hi hle
    obtain ⟨r,hr,b,he,hbit⟩ := e ⟨B,hb,hi⟩ hle
    exact ⟨r.val,r.mem,r.inf,hr,b.val,b.mem,b.inf,he,hbit⟩

end Idempotent_Ultrafilters.Universe.Bits
