module

public import Idempotent_Ultrafilters.UniverseTrackRank
public import Idempotent_Ultrafilters.UniverseRankBound

/-! # Transfer of countable searches on the reflecting reservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Track

/-- The graph of the search may depend on an arbitrary sequence in the
outer model. A rank of this graph can be reflected along with the sequence;
this does not assert that the same sequence belongs to the smaller model. -/
theorem search_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {w : Mixed.Family} {R X : Set ℕ} (r : BranchReflection N w R)
    (hn : TransitiveZF N) (hk : K ∈ N) {U : V} (hu : U ∈ N)
    {Q : Rule} {P : ℕ → ℕ → Rule} (d : Track.Internal N Q) (l : Local Q)
    (p : EdgeInternal N P) (localP : ∀ i j, Local (P i j))
    (pw : EdgeInternal ((site h e.height).ext G) P)
    (solve : ∀ Y ∈ w, ∀ t, omegaGraph t ∈ N → (∀ i, t i ∈ U) → (∀ n, Q n Y t) →
      ¬ WellFounded (Edges P Y t))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite)
    {s : ℕ → V} (ms : omegaGraph s ∈ (site h e.height).ext G)
    (hs : ∀ i, s i ∈ U) (q : ∀ n, Q n X s) : ¬ WellFounded (Edges P X s) := by
  intro wf
  obtain ⟨L,mL,eq⟩ := edge_code ((site h e.height).generic_extension h hg) pw hx ms
  have wl : WellFounded (fun i j : ℕ => ZFSet.pair (nat i) (nat j) ∈ L) :=
    Subrelation.wf (fun a => (eq _ _).mp a) wf
  obtain ⟨f,_,hf,ef⟩ := rank_bound e h hc hg mL wl
  obtain ⟨Y,hy,t,mt,ht,qt,wt⟩ := reflect_rank r hn hu hk d l p localP sx xi hs q hf
    (fun i j a => ef i j ((eq i j).mpr a))
  exact solve Y hy t mt ht qt wt

end Idempotent_Ultrafilters.Universe.Collapse
