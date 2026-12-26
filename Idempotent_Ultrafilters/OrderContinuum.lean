module

public import Idempotent_Ultrafilters.OrderShort

/-! # Internal size of the real domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem uncountable_reals (h : TransitiveZF M) : ¬ SmallSet M (family (reals M)) := by
  rintro ⟨f,hf,hfun,hcover⟩
  have t := first M 0
  have hd := (t.mem ((Term.param hf).app t h (fun _ _ => hfun))).neg
  obtain ⟨D,hD,he⟩ := hd.separate h h.infinity
  have hs : D ⊆ ZFSet.omega := fun x hx => ((he x).mp hx).1
  have hmem : D ∈ family (reals M) := mem_internal_power.mpr ⟨hD,hs⟩
  obtain ⟨n,hn⟩ := hcover D hmem
  have heq := (he (nat n)).trans (and_iff_right (nat_mem_omega n))
  rw [hfun.apply_eq hn] at heq
  exact not_iff_self heq.symm

/-- The well-order formulation of the continuum hypothesis. -/
def ContinuumHypothesis (M : Set V) :=
  ¬ SmallSet M (family (reals M)) ∧ ShortReals M

theorem ch_extension (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) :
    ∃ N : Set V, N.Countable ∧ TransitiveZF N ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧ InternalChoice N ∧
      ContinuumHypothesis N := by
  obtain ⟨N,hn,hN,hs,he,ho,hw,ha⟩ := short_extension h hm hc ht
  exact ⟨N,hn,hN,hs,he,ho,ha,uncountable_reals hN,hw⟩

end Idempotent_Ultrafilters.Universe
