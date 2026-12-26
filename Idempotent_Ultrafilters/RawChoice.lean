module

public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.UniverseOrderAbsolute
public import Idempotent_Ultrafilters.RawCover
public import Idempotent_Ultrafilters.UniverseBoundaries

/-!
# Choice in a real-preserving extension

The internal well-ordering theorem gives a ground cover with a single
real tag. Valuation transports the cover. Since all reals were already
present, the ground well-order of the reals still orders the entire
real domain, even for new nonempty subfamilies.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- Use the element itself as the index, and the empty real as a tag. -/
theorem InternalChoice.cover (hc : InternalChoice M) (h : TransitiveZF M) : Cover M := by
  intro A ha
  obtain ⟨L,hl,ho⟩ := hc.wellOrder h ha
  let a := first M 0
  obtain ⟨F,hf,he⟩ := ((a.pair (Term.param h.empty) h).pair a h).image h ha
  have hr : (∅ : Set ℕ) ∈ reals M := mem_reals.mpr (by rw [real_empty]; exact h.empty)
  refine ⟨A,ha,L,hl,ho,F,hf,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨b,_,e⟩ := (he _).mp hy
    obtain ⟨c,_,e'⟩ := (he _).mp hz
    obtain ⟨eb,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨ec,rfl⟩ := ZFSet.pair_inj.mp e'
    exact (ZFSet.pair_inj.mp (eb.trans ec.symm)).1
  · intro y hy
    refine ⟨y,hy,∅,hr,(he _).mpr ⟨y,hy,?_⟩⟩
    rw [real_empty]

theorem OrdersReals.upward (ho : OrdersReals M) (h : TransitiveZF M)
    (hs : M ⊆ N) (he : reals M = reals N) : OrdersReals N := by
  obtain ⟨L,hl,hw⟩ := ho
  refine ⟨L,hs hl,?_⟩
  rw [← he]
  exact hw.upward h (reals_mem h) hl

theorem Site.choice {P : Type} [Preorder P] (S : Site M P) (h : TransitiveZF M)
    {G : Set P} (hg : IsFilter G) (hN : TransitiveZF (S.ext G))
    (hc : InternalChoice M) (he : reals M = reals (S.ext G)) :
    InternalChoice (S.ext G) := by
  have ht := S.cover h hg hN (hc.cover h) (fun ho => ho.upward)
  have ho : OrdersReals M := hc.wellOrder h (reals_mem h)
  exact ht.choice hN ((ho.upward h (S.includes h hg) he).realChoice hN)

end Idempotent_Ultrafilters.Universe
