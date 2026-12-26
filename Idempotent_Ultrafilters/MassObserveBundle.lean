module

public import Idempotent_Ultrafilters.MassObserveSound

/-! # Uniform probability law for a bounded family of coded samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law.Orbit Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}
  (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

structure Bundle (G : Set (P K)) (F : Words.Family) (r : Set ℕ) where
  small : Set V
  mid : Intermediate e h G small
  parameter : r ∈ reals small
  base : Mixed.Family
  select : SelectiveOn small base
  reservoir : Set ℕ
  inside : reservoir ∈ reals ((site h e.height).ext G)
  pseudo : Pseudo base reservoir
  data : System small ((site h e.height).ext G) base reservoir
  listing : data.ListAll
  catalog : Law.Catalog
  region : Set Law.Sample
  measurable : MeasurableSet region
  large : (listing.law numbers).toMeasure region = 1
  certified : ∀ z ∈ region,
    data.Single listing.pos numbers.toEmbedding (Listing.ofCatalog catalog).tests univ z
  reads : ∀ z ∈ region,
    Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals ((site h e.height).ext G) →
    Reading e h G small F (Listing.ofCatalog catalog).tests z
  paired : ∀ A ∈ reals ((site h e.height).ext G), ∀ X ∈ reals ((site h e.height).ext G),
    X ⊆ reservoir → X.Infinite → ∃ π : ProbabilityMeasure Triple,
      Coupling (Listing.ofCatalog catalog) (listing.law numbers).toMeasure (numbers ⁻¹' A) π ∧
      Meets (Listing.ofCatalog catalog) (numbers ⁻¹' A) π X

variable {e h}

theorem Bundle.coded {r : Set ℕ} {F} (b : Bundle e h G F r)
    (hg : (site h e.height).GroundGeneric G) :
    Dyadic.code ((b.listing.law numbers).map (Dyadic.sampleDigits (Dyadic.weave numbers))) ∈
      reals ((site h e.height).ext G) := by
  have hw := (site h e.height).generic_extension h hg
  exact b.data.marginal_code numbers b.listing.pos hw (b.mid.sub hg)
    (b.listing.available_pos hw (b.mid.sub hg))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
