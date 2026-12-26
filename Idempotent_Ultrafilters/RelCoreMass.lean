module

public import Idempotent_Ultrafilters.RelProfileLaw
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finite-prefix masses of internal signed cores

The union of the two sign tests at each length decreases to the event
of adherence to at least one sign. The sign is allowed to vary in a
finite test, but not in the limiting adherence statement.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Law MeasureTheory Set Filter
open scoped Topology

variable (M : Set V) (K : Bool → V) (σ : ℕ → Words.Word) {F : Tests}

/-- Either sign may certify this prefix. The two alternatives need not be disjoint. -/
def eventPrefix (F : Tests) (k : ℕ) : Set Sample :=
  prefixEvent M K false σ F k ∪ prefixEvent M K true σ F k

theorem prefixEvent_antitone (b : Bool) (F : Tests) : Antitone (prefixEvent M K b σ F) := by
  rintro i j le _ ⟨B,hb,R,hr,he,ha⟩
  exact ⟨B,hb,R,hr,he,fun k hk => ha k (Nat.lt_of_lt_of_le hk le)⟩

theorem eventPrefix_antitone (F : Tests) : Antitone (eventPrefix M K σ F) :=
  fun _ _ le => union_subset_union (prefixEvent_antitone M K σ false F le)
    (prefixEvent_antitone M K σ true F le)

theorem eventPrefix_measurable (hf : ∀ i m, Measurable (fun s => F i s m)) (k : ℕ) :
    MeasurableSet (eventPrefix M K σ F k) :=
  (prefixEvent_measurable M K false σ hf k).union (prefixEvent_measurable M K true σ hf k)

theorem event_eq_iInter (F : Tests) : event M K σ F = ⋂ k, eventPrefix M K σ F k := by
  unfold eventPrefix
  rw [iInter_union_of_antitone (prefixEvent_antitone M K σ false F)
    (prefixEvent_antitone M K σ true F),← adherent_eq_iInter,← adherent_eq_iInter]
  ext s
  simp only [event,mem_ofPred_eq,mem_union,Bool.exists_bool]

variable (ν : Measure Sample) [IsFiniteMeasure ν]

private theorem mass_iInter {U : ℕ → Set Sample} (ha : Antitone U)
    (hm : ∀ k, MeasurableSet (U k)) :
    ν.real (⋂ k, U k) = ⨅ k, ν.real (U k) := by
  rw [measureReal_def,ha.measure_iInter (fun k => (hm k).nullMeasurableSet)
    ⟨0,measure_ne_top ν _⟩,ENNReal.toReal_iInf (fun _ => measure_ne_top ν _)]
  rfl

theorem adherent_mass (b : Bool) (hf : ∀ i m, Measurable (fun s => F i s m)) :
    ν.real {s : Sample | Adherent M K b (σ ⁻¹' support s.1) (agreement F s)} =
      ⨅ k, ν.real (prefixEvent M K b σ F k) := by
  rw [adherent_eq_iInter]
  exact mass_iInter ν (prefixEvent_antitone M K σ b F) (prefixEvent_measurable M K b σ hf)

theorem event_mass (hf : ∀ i m, Measurable (fun s => F i s m)) :
    ν.real (event M K σ F) = ⨅ k, ν.real (eventPrefix M K σ F k) := by
  rw [event_eq_iInter]
  exact mass_iInter ν (eventPrefix_antitone M K σ F) (eventPrefix_measurable M K σ hf)

theorem event_mass_limit (hf : ∀ i m, Measurable (fun s => F i s m)) :
    Tendsto (fun k => ν.real (eventPrefix M K σ F k)) atTop (𝓝 (ν.real (event M K σ F))) := by
  rw [event_mass M K σ ν hf]
  exact tendsto_atTop_ciInf (fun _ _ le => measureReal_mono (eventPrefix_antitone M K σ F le))
    ⟨0,by rintro _ ⟨_,rfl⟩; exact measureReal_nonneg⟩

/-- A positive margin must work uniformly across all finite lengths. -/
theorem event_large_iff (hf : ∀ i m, Measurable (fun s => F i s m)) :
    1 / 2 < ν.real (event M K σ F) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ k, 1 / 2 + ε ≤ ν.real (eventPrefix M K σ F k) := by
  constructor
  · intro h
    refine ⟨_,sub_pos.mpr h,fun k => ?_⟩
    rw [add_sub_cancel]
    exact measureReal_mono ((event_eq_iInter M K σ F).le.trans (iInter_subset _ k))
  · rintro ⟨ε,hε,lo⟩
    rw [event_mass M K σ ν hf]
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hε) (le_ciInf lo)

end Idempotent_Ultrafilters.Universe.Rel.Profile
