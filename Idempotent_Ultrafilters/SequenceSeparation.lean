module

public import Idempotent_Ultrafilters.SequenceOrder
public import Idempotent_Ultrafilters.UniverseAvoidance

/-! # Avoidance in every generic extension by countable real sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M : Set V} {U : Mixed.Family}

noncomputable abbrev realSite (h : TransitiveZF M) := site h (reals_mem h)

theorem separation_pair (h : TransitiveZF M) (hc : DependentChoice M) (ht : Cover M)
    (no : ¬ HasIdempotent M) (hu : family U ∈ M) (hf : Mixed.FreeOn (reals M) U)
    {G : Set (P M (family (reals M)))} (hg : (realSite h).GroundGeneric G) :
    SeparationPair M ((realSite h).ext G) U := by
  obtain ⟨hn,sub,same,ord,choice,ch⟩ := extension h hc ht hg
  have pair := AvoidancePair.of_choice h hn sub same ⟨U,hu,hf⟩ no choice
  exact pair.separation ord hc (ht.no_order h no).2 choice ch hu hf

end Idempotent_Ultrafilters.Universe.SequenceSite
