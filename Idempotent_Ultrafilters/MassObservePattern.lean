module

public import Idempotent_Ultrafilters.MassObserveFinite

/-! # Finite observations on the sample space -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Law

set_option synthInstance.maxSize 512

variable {d : System N W v R} {F A : V} {f : Sheet d.B → Sample}

theorem from_pattern (ma : A ∈ d.stage.C) (fin : FiniteV F)
    (dep : Depends d.stage.X F A)
    (h : ∀ j : Member F, ∃ t : Sample → Bool, Continuous t ∧
      d.Meaning (constant (bit N (coords N d.H) j.val)) {y | t (f y) = true}) :
    ∃ U : Set Sample, IsClopen U ∧ d.Meaning (constant A) (f ⁻¹' U) := by
  have : Finite (Member F) := fin.to_subtype
  choose t ct mt using h
  choose p hp ep using fun j => (mt j).repr
  refine ⟨(fun z => fun j => t j z) ⁻¹' patterns A F,
    (isClopen_discrete (patterns A F)).preimage (continuous_pi ct),?_⟩
  apply (pattern_visible ma fin dep p hp).meaning.congr
  filter_upwards [ae_all_iff.mpr ep] with y hy
  have eq : (fun j => Decidable.decide (y ∈ p j)) = fun j => t j (f y) := by
    funext j
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact (hy j).symm
  exact iff_of_eq (congrArg (fun v => v ∈ patterns A F) eq)

theorem Meaning.error {s : V} {Q : Set (Sheet d.B)} (h : d.Meaning s Q)
    {P : ℕ → Set (Sheet d.B)} (m : ∀ i, d.Meaning (constant (readAt s i)) (P i)) :
    Tendsto (fun i => d.law.toMeasure.real ((Q \ P i) ∪ (P i \ Q))) atTop (𝓝 0) := by
  have e := h.event.2
  have a := e.diff_constant d.model d.stage.alg d.charge
  have b := e.constant_diff d.model d.stage.alg d.charge
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
    (by simpa only [zero_add] using a.add b)
  refine (measureReal_union_le _ _).trans ?_
  rw [(h.diff (m i)).volume_eq,((m i).diff h).volume_eq]
  exact le_rfl

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
