module

public import Idempotent_Ultrafilters.LawLiteralSystem
public import Idempotent_Ultrafilters.LawBorelBody
public import Idempotent_Ultrafilters.MassTagRegular

/-! # Approximating the exact reading region from inside -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace System

open Rel.Profile.Tag Idempotent_Ultrafilters.Universe.Dyadic

variable {M D : Set V} {K : V} {G : Set (P K)} {C : Listing}
  {ν : ProbabilityMeasure Law.Sample} {u : Set ℕ}

theorem region_core (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {ε : ℝ} (he : 0 < ε) (mu : u ∈ reals ((site h e.height).ext G))
    (code : Dyadic.code (ν.map (sampleDigits (weave numbers))) ∈ reals ((site h e.height).ext G))
    (big : ν.toMeasure (Sample.region u) = 1) :
    ∃ L, Dyadic.Closed ((site h e.height).ext G) L ∧
      (∀ z : Law.Sample, raw z ∈ L → z ∈ Sample.region u) ∧
      1 - ε < ν.toMeasure.real (samples (weave numbers) L) := by
  let W := (site h e.height).ext G
  have hw := (site h e.height).generic_extension h hg
  have n := least_reals hw
  have same : reals (overReals W) = reals W := n.same
  have small := Sample.gcode_trace n.zf (same.symm ▸ mu : u ∈ reals (overReals W))
  rw [same] at small
  obtain ⟨J,cj,_,tr,sgn,_,p⟩ := over_reals_sample_regular e h hm hc hg
    (weave numbers) ν (same.symm ▸ code) _ small ε he
  rw [same] at tr
  have cl := fun j => (cj j).transfer n.zf hw same
  have zero : ν.toMeasure (samples (weave numbers) (J false)) = 0 := by
    by_contra ne
    obtain ⟨z,hz,inR,mz⟩ := Sample.on_compact hw ((models e h hc hg).choice.dependentChoice hw)
      mu big (cl false).1 ne
    exact Bool.false_ne_true ((sgn false _ ((tr false z mz).mp hz)).mp ⟨mz,inR⟩)
  refine ⟨J true,cl true,fun z t => ((sgn true _ t).mpr rfl).2,?_⟩
  have bound := p.trans_le (measureReal_union_le _ _)
  simpa only [measureReal_def,zero,ENNReal.toReal_zero,zero_add] using bound

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
