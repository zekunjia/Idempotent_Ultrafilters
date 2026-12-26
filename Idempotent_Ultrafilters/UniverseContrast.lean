module

public import Idempotent_Ultrafilters.UniversePlain
public import Idempotent_Ultrafilters.UniverseEllis

/-! # Old parameters and new idempotents in a real-preserving extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem no_choice (h : TransitiveZF M) (hn : ¬ HasIdempotent M) : ¬ InternalChoice M :=
  fun hc => hn (hc.idempotent h)

/-- The witness can be chosen old. Every new free idempotent defeats
avoidance for itself and is not definable even with an arbitrary old
family as oracle, in addition to parameters of both sorts. -/
theorem separation_transfer (hM : TransitiveZF M) (hN : TransitiveZF N)
    (hsub : M ⊆ N) (he : reals M = reals N) (hc : InternalChoice N)
    (hf : HasFree M) (hn : ¬ HasIdempotent M) :
    ¬ InternalChoice M ∧ HasWitness M ∧ HasWitness N ∧ HasIdempotent N ∧
      ∃ D, family D ∈ N ∧ family D ∉ M ∧ Mixed.FreeOn (reals N) D ∧
        Mixed.IdempotentOn (reals N) D ∧ ¬ Mixed.AvoidsOn (reals N) D ∧
        ¬ Mixed.ParameterFreeOn (reals N) D ∧
        ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D := by
  have h := hc.idempotent hN
  obtain ⟨hw,hd⟩ := contrast hM hsub he hn hf
  refine ⟨no_choice hM hn,(contrast hM (Set.Subset.refl M) rfl hn hf).1,hw,h,?_⟩
  obtain ⟨D,hm,hf',hi⟩ := h
  obtain ⟨hold,ha⟩ := hd D hm hf' hi
  exact ⟨D,hm,hold,hf',hi,ha,not_defined_from_old hM he hn hf' hi⟩

end Idempotent_Ultrafilters.Universe
