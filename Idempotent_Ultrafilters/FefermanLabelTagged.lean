module

public import Idempotent_Ultrafilters.FefermanReals
public import Idempotent_Ultrafilters.InnerCover

/-! # Real tags for serial relations in the finite-stage real model

The seed is the set of all reals of this model. Its ordinal-real inner
model therefore already contains the seed and the required ordinals.
No choice principle in the finite-stage real model is used here.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {h : TransitiveZF M} {G : Set (P rows)}

theorem model_eq_inner (hg : (cohen h).GroundGeneric G) :
    model h G = realInner (model h G) := by
  have w := zf h hg
  have a : seed h G ∈ realInner (model h G) := by
    rw [← real_domain hg,← realInner.same_reals w]
    exact reals_mem (realInner.zf w)
  apply Set.Subset.antisymm _ (realInner.subset _)
  apply RelativeL.minimal (realInner.zf w) a
  intro x mx ox
  exact (realInner.same_ordinals w ox).mpr (RelativeL.ordinals
    ((cohen h).generic_extension h hg) (seed_transitive h hg) mx ox)

theorem cover (hg : (cohen h).GroundGeneric G) : Cover (model h G) := by
  rw [model_eq_inner hg]
  exact realInner.cover (zf h hg)

theorem tagged (hg : (cohen h).GroundGeneric G) : Tagged (model h G) :=
  (cover hg).tagged (zf h hg)

end Idempotent_Ultrafilters.Universe.Feferman
