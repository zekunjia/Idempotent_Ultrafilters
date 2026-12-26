module

public import Idempotent_Ultrafilters.LawBorelSystem

/-! # Internal full-measure one-sample readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Bundle

open ForcingName Set Words Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {F : Words.Family} {r : Set ℕ}
  (b : Bundle e h G F r) (hm : M.Countable) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

include hm hc hg

theorem borel_single :
    let W := (site h e.height).ext G
    ∃ u ∈ reals W, IsGδ (Sample.region u) ∧
      (b.listing.law numbers).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, b.data.Single b.listing.pos numbers.toEmbedding
        (Rel.Profile.Tag.reading b.listing.address) univ z := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  obtain ⟨sb,sc⟩ := mass_size e h hc hg b.mid b.data.choice b.data.universe_mem b.data.hered
    b.data.sub b.data.stage rfl
  have cover := mass_cover e h hc hg b.mid b.data.choice b.data.stage.site.inside sc
  have sp := small_power_of_cover e h hc hg b.mid b.data.stage.site.inside cover
  obtain ⟨u,mu,p,read⟩ := b.listing.region_of_small (b.mid.countable hm) hw dc (b.mid.sub hg)
    sb sc sp b.select.1.univ
  exact ⟨u,mu,Sample.region_gdelta u,p,read⟩

/-- The same real code specifies the ambient full-measure set and the
internal trace, both in the full extension and in the least real model.
The comparison bit is uniform over all internal realizers of the sample. -/
theorem borel_reading
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! a : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) a Y) :
    let W := (site h e.height).ext G
    let T := Rel.Profile.Tag.reading b.listing.address
    ∃ u ∈ reals W, IsGδ (Sample.region u) ∧ MeasurableSet (Sample.region u) ∧
      (b.listing.law numbers).toMeasure (Sample.region u) = 1 ∧
      family {A ∈ reals W | Sample.GCode u A} ∈ W ∧
      family {A ∈ reals W | Sample.GCode u A} ∈ overReals W ∧
      (∀ z ∈ Sample.region u, b.data.Single b.listing.pos numbers.toEmbedding T univ z) ∧
      ∀ z ∈ Sample.region u, Rel.Profile.Tag.raw z ∈ reals W → Reading e h G b.small F T z := by
  intro W T
  have hw := (site h e.height).generic_extension h hg
  have lm := least_reals hw
  obtain ⟨u,mu,g,p,read⟩ := b.borel_single hm hc hg
  have mi : u ∈ reals (overReals W) := lm.same.symm ▸ mu
  have ti := Sample.gcode_trace lm.zf mi
  rw [lm.same] at ti
  exact ⟨u,mu,g,g.measurableSet,p,Sample.gcode_trace hw mu,ti,read,fun z hz mz =>
    b.listing.reading e h hc hg b.mid b.parameter compare (read z hz) mz⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Bundle
