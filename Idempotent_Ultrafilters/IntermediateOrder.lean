module

public import Idempotent_Ultrafilters.ArrayDensity
public import Idempotent_Ultrafilters.ArrayOrder
public import Idempotent_Ultrafilters.GroundArray
public import Idempotent_Ultrafilters.RawUltrafilter
public import Idempotent_Ultrafilters.UniverseOrderAbsolute

/-!
# Well-ordering the reals over an intermediate model

Suppose a transitive model with dependent choice lies between a ground
model and its extension by internally countable forcing. After adjoining
a generic ultrafilter to the intermediate model, row tests on ground
arrays produce every real. A ground well-order of the arrays then
well-orders the reals, even if the intermediate model had no such order.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] (S : Site M P)
    {G : Set P} {H : Set (Reservoir N)}

/-- In the reservoir extension of the intermediate model, the ground
arrays surject onto the entire real domain by the generic row test. -/
theorem intermediate_arrays (h : TransitiveZF M) (hs : SmallSet M S.carrier)
    (hg : S.GroundGeneric G) (hn : TransitiveZF N) (dc : DependentChoice N)
    (lo : M ⊆ N) (hi : N ⊆ S.ext G) (hv : Generic H) :
    ∀ r ∈ reals ((reservoirSite hn).ext H), ∃ y ∈ reals M, ∀ i : ℕ,
      i ∈ r ↔ {k : ℕ | Bases.cell i k ∈ y} ∈ genericFamily H := by
  rw [← (hv.adjoins hn dc).same]
  apply Generic.read_array hn (lo (reals_mem h)) _ hv
  exact fun _ hx ix => S.ground_array h hs hg (hi hx) ix

/-- Only a well-order of the ground reals is required, not full choice
or external countability of the ground. -/
theorem intermediate_order (h : TransitiveZF M) (ho : OrdersReals M)
    (hs : SmallSet M S.carrier) (hg : S.GroundGeneric G)
    (hn : TransitiveZF N) (dc : DependentChoice N)
    (lo : M ⊆ N) (hi : N ⊆ S.ext G) (hv : Generic H) :
    OrdersReals ((reservoirSite hn).ext H) := by
  obtain ⟨L,ml,well⟩ := ho
  have ext := hv.adjoins hn dc
  have sub := lo.trans ext.includes
  exact array_orders_reals ext.zf (sub (reals_mem h)) (fun _ e => sub e) ext.added
    (sub ml) (well.upward h (reals_mem h) ml) (S.intermediate_arrays h hs hg hn dc lo hi hv)

end Idempotent_Ultrafilters.Universe.Site
