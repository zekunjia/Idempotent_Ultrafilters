module

public import Idempotent_Ultrafilters.InnerCodes
public import Idempotent_Ultrafilters.SeedOrder
public import Idempotent_Ultrafilters.SeedCode
public import Idempotent_Ultrafilters.UniverseCoverDC

/-! # Well-ordered covers and dependent choice in the ordinal-real inner model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace realInner

theorem cover (h : TransitiveZF M) : Cover (realInner M) := by
  have hn := zf h
  exact (seed_cover h).cover_of_coding (C := SeedCode (realInner M)) hn (pure_order hn)
    ⟨seedCode_def hn,SeedCode.unique hn,fun _ _ _ a => a.pure,seedCode_exists hn⟩

theorem dependent (h : TransitiveZF M) (hc : DependentChoice M) :
    DependentChoice (realInner M) :=
  (cover h).descend_dc (zf h) h (subset M) (same_reals h) hc

end realInner

end Idempotent_Ultrafilters.Universe
