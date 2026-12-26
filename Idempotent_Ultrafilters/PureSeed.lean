module

public import Idempotent_Ultrafilters.UniverseCover
public import Idempotent_Ultrafilters.SeedParams

/-! # Finite ordered trees with ordinal leaves -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

inductive PureSeed : V → Prop
  | ord {x : V} (hx : x.IsOrdinal) : PureSeed x
  | pair {x y : V} (hx : PureSeed x) (hy : PureSeed y) : PureSeed (ZFSet.pair x y)

end Idempotent_Ultrafilters.Universe
