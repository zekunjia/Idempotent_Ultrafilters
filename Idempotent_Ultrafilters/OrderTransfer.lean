module

public import Idempotent_Ultrafilters.OrderClosure

/-! # Real-preserving choice and mixed definability -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- Forcing supplies the containing choice model. The nonexistence of
idempotents in the ground model is a separate hypothesis. -/
theorem mixed_extension (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) (hn : ¬ HasIdempotent M)
    {U : Mixed.Family} (hu : family U ∈ M) (hf : Mixed.FreeOn (reals M) U) :
    ∃ N : Set V, N.Countable ∧ TransitiveZF N ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧ InternalChoice N ∧
      family U ∈ N ∧ Mixed.FreeOn (reals N) U ∧ Mixed.AvoidsOn (reals N) U ∧
      HasIdempotent N ∧
      ∀ D, family D ∈ N → Mixed.FreeOn (reals N) D → Mixed.IdempotentOn (reals N) D →
        family D ∉ M ∧ ¬ Mixed.AvoidsOn (reals N) D ∧ ¬ Mixed.ParameterFreeOn (reals N) D ∧
          ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D := by
  obtain ⟨N,hnc,hN,hs,he,ho,_,ha⟩ := choice_extension h hm hc ht
  obtain ⟨hu',hf',_,hw⟩ := transfer h hs he hn hu hf
  refine ⟨N,hnc,hN,hs,he,ho,ha,hu',hf',hw,ha.idempotent hN,?_⟩
  intro D hd hfd hi
  obtain ⟨hold,hna⟩ := (contrast h hs he hn ⟨U,hu,hf⟩).2 D hd hfd hi
  exact ⟨hold,hna,not_defined_from_old h he hn hfd hi⟩

end Idempotent_Ultrafilters.Universe
