module

public import Idempotent_Ultrafilters.CompareIntermediateTrace

/-!
# Collapse truth above a small intermediate generic

The set of labels of the intermediate generic is captured in a bounded
initial segment. The intervening rows factor through the generic, and
the remaining quotient is absorbed into the unbounded tail.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

theorem labels_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) {I : Type} [Preorder I]
    (T : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    {A : V} (hA : A ∈ D) (sub : T.carrier ⊆ A) {H : Set I}
    (hh : T.GroundGeneric H) (hy : T.labels H ∈ (site h e.height).ext G) :
    let N := T.ext H
    ∀ φ : Formula 2, ∀ x ∈ N, ∀ y ∈ N, possible N K φ x y ↔
      φ.sat ((site h e.height).ext G) (args x y) := by
  intro N φ x hx y hy'
  exact ((stage_intermediate e h hg ha).extend hc hg T hA sub hh hy).transfer hm hc hg φ hx hy'

end Idempotent_Ultrafilters.Universe.Collapse
