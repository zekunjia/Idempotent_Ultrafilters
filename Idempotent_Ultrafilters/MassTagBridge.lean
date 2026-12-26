module

public import Idempotent_Ultrafilters.LawReflectBundle
public import Idempotent_Ultrafilters.RelTagCores

/-! # Marginals and the addressed reading of a bundled law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit Collapse RelativeL Rel.Profile.Tag
set_option synthInstance.maxSize 512

namespace Bundle

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {F : Words.Family} {r : Set ℕ}
  (b : Bundle e h G F r) (hm : M.Countable) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

theorem reads_copies :
    ∀ᵐ z ∂(b.listing.law numbers).toMeasure, ∀ i m,
      (Listing.ofCatalog b.catalog).tests i z m = Rel.Profile.Tag.reading b.listing.address i z m := by
  have a : ∀ᵐ z ∂(b.listing.law numbers).toMeasure, z ∈ b.region :=
    (mem_ae_iff_prob_eq_one b.measurable).mpr b.large
  exact a.mono fun _ hz i m => Bool.eq_iff_iff.mpr
    (b.listing.copy_answer (b.certified _ hz) (b.listing.located i m)).symm

include hg in
theorem pairs : let W := (site h e.height).ext G
    ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ b.reservoir → X.Infinite →
      Coupled (b.listing.law numbers).toMeasure
        (Law.Paired (Listing.ofCatalog b.catalog).tests (Arrays.mask A) X) := by
  intro W A ma X mx d xi
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨_,u,t⟩ := b.paired _ (shift_mem hw ma 1) X mx d xi
  have eq : Arrays.mask A = numbers ⁻¹' Universe.shift A 1 := by
    ext w
    change encode w ∈ A ↔ encode w - 1 + 1 ∈ A
    have q := lo_lt_encode w
    rw [show encode w - 1 + 1 = encode w by omega]
  rw [eq]
  exact u.coupled t

end Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
