module

public import Idempotent_Ultrafilters.MassTagBridge

/-! # The half bound for the sample law of the listed rows -/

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

include hm hc hg

theorem half (int : Arrays.Internal (overReals ((site h e.height).ext G)) F)
    (co : Coherent F) (tot : Arrays.Total (overReals ((site h e.height).ext G)) F)
    {J : Bool → Mixed.Family}
    (cl : ∀ a, Dyadic.Closed ((site h e.height).ext G) (J a))
    (ok : Correct ((site h e.height).ext G) b.listing.address J F) :
    (b.listing.law numbers).toMeasure.real (combined J) ≤ 1 / 2 := by
  let W := (site h e.height).ext G
  have hw : TransitiveZF W := (site h e.height).generic_extension h hg
  have cw : W.Countable := ((site h e.height).names_countable hm).image _
  have n := least_reals hw
  have same : reals (overReals W) = reals W := n.same
  have iw : Arrays.Internal W F := by
    obtain ⟨x,mx,ex⟩ := int
    exact ⟨x,n.sub mx,ex⟩
  have tw : Arrays.Total W F := by
    intro I mi p d
    obtain ⟨f,mf,t⟩ := p
    exact tot I (same.symm ▸ mi) ⟨f,(arrays_iff n.zf hw same f).mpr mf,t⟩ d
  exact ok.half hw cw (models e h hc hg).choice (b.listing.index hw (b.mid.sub hg))
    iw tw co b.inside b.pseudo.1 cl b.reads_copies (b.pairs hg)

end Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
