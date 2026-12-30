module

public import Idempotent_Ultrafilters.MassBoundShift
public import Idempotent_Ultrafilters.LawWindowRealize

/-! # Realizing every finite trial and every translated marginal by one law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

open MeasureTheory Filter
open scoped Topology

variable {μ : ProbabilityMeasure (Board M B)}

theorem readings_of_ready (h : TransitiveZF M) (hm : M.Countable)
    (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (ready : ∀ t ∈ B, Ready M H B w t) :
    ∃ μ, Reads M H B w μ := by
  let _ := countable_member h hm mb
  let _ := countable_member h hm (masks_mem h)
  have alg := active_alg h mh mb
  choose P hp using fun i => hw.realize h (world_mem h mh) (board M H B i)
  obtain ⟨μ,t⟩ := Law.Cube.limit (Ultrafilter.of (atTop : Filter ℕ)) P
  refine ⟨μ,fun A ha => ?_⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure A)).comp (t _ ha)
  exact lim.congr' (Eventually.of_forall fun i => hp i A ha
    (h.transitive alg.family (alg.clopen _ (board_active_of_ready h mh mb sub ready i) A ha)))

theorem readings (h : TransitiveZF M) (hm : M.Countable)
    (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w) :
    ∃ μ, Reads M H B w μ :=
  readings_of_ready h hm mh mb sub hw good.2.1

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
