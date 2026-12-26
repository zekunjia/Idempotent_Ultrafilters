module

public import Idempotent_Ultrafilters.MassObserveBundle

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

theorem build_bundle (hm : M.Countable)
    (F : Words.Family) {r : Set ℕ} (mr : r ∈ reals ((site h e.height).ext G))
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y)
    {X : Set ℕ} (mx : X ∈ reals ((site h e.height).ext G)) (xi : X.Infinite) :
    ∃ b : Bundle e h G F r, b.reservoir ⊆ X ∧ X ∈ b.base := by
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨N,v,R,inside,m,inc,parameter,_,sel,xv,sub,pseudo,_,⟨d⟩⟩ :=
    supply e h hm hc hg r mr X mx xi
  obtain ⟨g,mg,onto⟩ := (d.enumerate e h hc hg m).2
  let l : d.ListAll := ⟨g,onto,mg⟩
  obtain ⟨C,⟨U,mu,lu,q⟩,p⟩ := l.joint numbers hw inc (m.countable hm) sel.1.univ
  exact ⟨⟨N,m,parameter,v,sel,R,inside,pseudo,d,l,C,U,mu,lu,q,
    fun z hz mz => l.reading e h hc hg m parameter compare (q z hz) mz,p⟩,sub,xv⟩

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
