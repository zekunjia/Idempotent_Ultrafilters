module

public import Idempotent_Ultrafilters.LawAbsoluteSample
public import Idempotent_Ultrafilters.LawExtraListing

/-! # Finite approximation of a term equation on its own coordinates

The local inputs are the original bits, the answer of the term, and
the answers at its immediate children. Missing children give the
constant false. No other term's answer is needed, and the enumeration
need not be injective.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit.Listing

open Set Words MeasureTheory Cube
open scoped ENNReal symmDiff

variable (L : Listing)

abbrev Wire := Word ⊕ ℕ

def wires (i : ℕ) (s : Sample) : Wire → Bool :=
  Sum.elim s.1 fun j => Nat.casesOn j (s.2 i) (L.answers i s)

theorem wires_measurable (i : ℕ) : Measurable (L.wires i) := by
  apply Measurable.of_eval
  rintro (w | (_|n))
  · exact (measurable_pi_apply w).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd
  · change Measurable fun s : Sample => L.answers i s n
    unfold answers
    cases L.index i n with
    | none => exact measurable_const
    | some j => exact (measurable_pi_apply j).comp measurable_snd

theorem wires_continuous (i : ℕ) : Continuous (L.wires i) := by
  apply continuous_pi
  rintro (w | (_|n))
  · exact (continuous_apply w).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd
  · change Continuous fun s : Sample => L.answers i s n
    unfold answers
    cases L.index i n with
    | none => exact continuous_const
    | some j => exact (continuous_apply j).comp continuous_snd

def check (i n : ℕ) : Set (Wire → Bool) :=
  {x | (L.term i).test (((fun w => x (.inl w)),(fun k => x (.inr (k+1)))),n) = x (.inr 0)}

theorem check_measurable (i n : ℕ) : MeasurableSet (L.check i n) :=
  measurableSet_eq_fun ((L.term i).measurable_test.comp
    (((cut_measurable Sum.inl).prodMk (cut_measurable (fun k => Sum.inr (k+1)))).prodMk
      measurable_const)) (measurable_pi_apply _)

def equation (i n : ℕ) : Set Sample := {s | L.tests i s n = s.2 i}

theorem read_check (i n : ℕ) : L.wires i ⁻¹' L.check i n = L.equation i n := rfl

theorem observed (i n : ℕ) :
    L.observe ⁻¹' L.equation i n = tableTest (0,L.term i) n := by
  ext x
  have child (k) : (L.term i).child k = (L.index i k).map L.term := by
    rw [term,L.base.child,L.child,Option.map_map]
    rfl
  have a : L.answers i (L.observe x) =
      fun k => (((L.term i).child k).map fun t => x (.inr (0,t))).getD false := by
    funext k
    rw [child,Option.map_map]
    rfl
  simp only [mem_preimage,equation,tests,mem_ofPred_eq,a,tableTest,Shift.mask_zero]
  simp [observe,Catalog.observe,term]

variable {L} {μ : ProbabilityMeasure TablePoint} {ν : ProbabilityMeasure Sample}

def SameAtoms (L : Listing) (μ : ProbabilityMeasure TablePoint) (ν : ProbabilityMeasure Sample) :=
  Agree μ (pack ∘ L.observe) ν pack

theorem canonical (L : Listing) (μ : ProbabilityMeasure TablePoint) :
    L.SameAtoms μ (μ.map L.observe) :=
  Agree.of_map_eq (pack_measurable.comp L.measurable_observe) pack_measurable
    (map_map μ pack_measurable L.measurable_observe).symm

namespace SameAtoms

variable (h : L.SameAtoms μ ν)

include h

theorem coded {M : Set Universe.V} {A : Set Sample}
    (a : Universe.Sample.BorelCode M A) :
    μ.val (L.observe ⁻¹' A) = ν.val A :=
  Universe.Sample.BorelCode.transfer (X := L.observe) (Y := id) a h

theorem local_law (i : ℕ) : Agree μ (L.wires i ∘ L.observe) ν (L.wires i) :=
  Agree.post h ((L.wires_measurable i).comp unpack_measurable)

theorem probability (i n : ℕ) :
    μ.val (tableTest (0,L.term i) n) = ν.val (L.equation i n) := by
  rw [← L.observed,← L.read_check]
  exact (h.local_law i).measure (L.check_measurable i n)

/-- A prescribed finite table has exactly the same error on the two
spaces. In particular any strict error bound transfers unchanged. -/
theorem error (i n : ℕ) (J : Finset Wire) (A : Set (J → Bool)) :
    μ.val ((Event.table J A).read (L.wires i ∘ L.observe) ∆ tableTest (0,L.term i) n) =
      ν.val ((Event.table J A).read (L.wires i) ∆ L.equation i n) := by
  obtain ⟨c,hc⟩ := Event.exists_code (L.check_measurable i n)
  have e := (h.local_law i).error (.table J A) c
  rw [← c.preimage,← c.preimage,hc,preimage_comp,L.read_check,L.observed] at e
  exact e

theorem approximation (i n : ℕ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (J : Finset Wire) (A : Set (J → Bool)), IsClopen ((Event.table J A).read (L.wires i)) ∧
      μ.val ((Event.table J A).read (L.wires i ∘ L.observe) ∆ tableTest (0,L.term i) n) < ε ∧
      ν.val ((Event.table J A).read (L.wires i) ∆ L.equation i n) < ε := by
  obtain ⟨c,hc⟩ := Event.exists_code (L.check_measurable i n)
  obtain ⟨J,A,_,t⟩ := (h.local_law i).approximate c he
  rw [← c.preimage,hc,L.read_check] at t
  refine ⟨J,A,?_,by rw [h.error]; exact t,t⟩
  have m : (Event.table J A).body ∈ measurableCylinders (fun _ : Wire => Bool) :=
    (mem_measurableCylinders _).mpr ⟨J,A,(Set.to_countable A).measurableSet,rfl⟩
  rw [← Event.preimage]
  exact (cylinder_clopen m).preimage (L.wires_continuous i)

end SameAtoms

end Idempotent_Ultrafilters.Law.Orbit.Listing
