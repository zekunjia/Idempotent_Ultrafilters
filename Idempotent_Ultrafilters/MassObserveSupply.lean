module

public import Idempotent_Ultrafilters.MassObserveBundle
public import Idempotent_Ultrafilters.MassCodedCoupling

/-! # A common reservoir and coded sample law from the collapse -/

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

include hc hg

theorem build_coded_bundle (hm : M.Countable)
    (F : Words.Family) {r : Set ℕ} (mr : r ∈ reals ((site h e.height).ext G))
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y)
    {X : Set ℕ} (mx : X ∈ reals ((site h e.height).ext G)) (xi : X.Infinite) :
    ∃ b : Bundle e h G F r, b.reservoir ⊆ X ∧ X ∈ b.base ∧
      ∀ A ∈ reals ((site h e.height).ext G), ∀ Y ∈ reals ((site h e.height).ext G),
        Y ⊆ b.reservoir → Y.Infinite →
        ∃ π : ProbabilityMeasure Triple,
          Coupling (Listing.ofCatalog b.catalog) (b.listing.law numbers).toMeasure
            (numbers ⁻¹' A) π ∧ Meets (Listing.ofCatalog b.catalog) (numbers ⁻¹' A) π Y ∧
          Dyadic.code (π.map (tripleDigits numbers)) ∈ reals ((site h e.height).ext G) := by
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨N,v,R,inside,m,inc,parameter,_,sel,xv,sub,pseudo,reflect,⟨d⟩⟩ :=
    supply e h hm hc hg r mr X mx xi
  obtain ⟨g,mg,onto⟩ := (d.enumerate e h hc hg m).2
  let l : d.ListAll := ⟨g,onto,mg⟩
  obtain ⟨C,he⟩ := l.catalog numbers sel.1.univ
  obtain ⟨U,mu,lu,q⟩ := l.complete.borel (m.countable hm) sel.1.univ he
  have p := fun (A) (ha : A ∈ reals ((site h e.height).ext G))
      (Y) (hy : Y ∈ reals ((site h e.height).ext G)) (sy : Y ⊆ R) (yi : Y.Infinite) =>
    coded_coupling numbers hc hg m reflect sel.1 d l.pos (l.available_pos hw inc)
      (C := Listing.ofCatalog C) (fun _ _ eq => congrArg l.pos (C.inj eq)) he ha hy sy yi
  refine ⟨⟨N,m,parameter,v,sel,R,inside,pseudo,d,l,C,U,mu,lu,q,
    fun z hz mz => l.reading e h hc hg m parameter compare (q z hz) mz,?_⟩,sub,xv,p⟩
  intro A ha Y hy sy yi
  obtain ⟨π,a,b,_⟩ := p A ha Y hy sy yi
  exact ⟨π,a,b⟩

theorem build_bundle (hm : M.Countable)
    (F : Words.Family) {r : Set ℕ} (mr : r ∈ reals ((site h e.height).ext G))
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y)
    {X : Set ℕ} (mx : X ∈ reals ((site h e.height).ext G)) (xi : X.Infinite) :
    ∃ b : Bundle e h G F r, b.reservoir ⊆ X ∧ X ∈ b.base := by
  obtain ⟨b,sub,xv,_⟩ := build_coded_bundle e h hc hg hm F mr compare mx xi
  exact ⟨b,sub,xv⟩

/-- The comparison seed is chosen before the initial reservoir and all
subsequent translations. No exclusion principle is used to supply the law. -/
theorem array_law (hm : M.Countable) :
    let W := (site h e.height).ext G
    let L := overReals W
    ∀ F : Words.Family, Arrays.Internal L F → Coherent F → Arrays.Total L F →
      ∃ r ∈ reals W, ∀ X ∈ reals W, X.Infinite →
        ∃ b : Bundle e h G F r, b.reservoir ⊆ X ∧ X ∈ b.base := by
  intro W L F a b t
  obtain ⟨r,mr,q⟩ := array_comparison e h hm hc hg F a b t
  exact ⟨r,mr,fun _ mx xi => build_bundle e h hc hg hm F mr q mx xi⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
