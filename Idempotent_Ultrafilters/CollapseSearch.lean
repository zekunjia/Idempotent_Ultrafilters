module

public import Idempotent_Ultrafilters.UniverseSearchRule
public import Idempotent_Ultrafilters.UniverseSearchInternal

/-! # Internal solutions of reflected finite searches -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Track

theorem query_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {w : Mixed.Family} {R X : Set ℕ} (r : BranchReflection N w R)
    (hn : TransitiveZF N) (hk : K ∈ N) {U : V} (hu : U ∈ N)
    {Q : Rule} {C : Query} (d : Track.Internal N Q) (l : Local Q)
    (fin : C.FiniteTest) (p : Query.Coded N C) (pw : Query.Coded ((site h e.height).ext G) C)
    (solve : ∀ Y ∈ w, ∀ t, omegaGraph t ∈ N → (∀ i, t i ∈ U) → (∀ n, Q n Y t) →
      ∃ u, ∀ n, C n Y t u)
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite)
    {s : ℕ → V} (ms : omegaGraph s ∈ (site h e.height).ext G)
    (hs : ∀ i, s i ∈ U) (q : ∀ n, Q n X s) :
    ∃ u, MapCode ((site h e.height).ext G) u ∧ ∀ n, C n X s u := by
  have hw := (site h e.height).generic_extension h hg
  have cw := (site h e.height).full_choice h hg.1 hw hc
  have wf := search_transfer e h hc hg r hn hk hu d l
    (Query.test_internal hn p) (Query.test_local fin) (Query.test_internal hw pw)
    (fun Y hy t mt ht qt => (Query.search fin Y t).mpr (solve Y hy t mt ht qt))
    hx sx xi ms hs q
  rw [Query.edges_eq] at wf
  refine (search_internal (Q := fun n u => C n X s u) hw cw ?_
    (fin.choices X s) (fin.down X s)).mp wf
  intro k i hi
  have eq : readAt (omegaGraph s) = s := funext (readAt_graph s)
  simpa only [eq] using pw (X := fun _ => X) hi (Term.param hx) (Term.param ms)

end Idempotent_Ultrafilters.Universe.Collapse
