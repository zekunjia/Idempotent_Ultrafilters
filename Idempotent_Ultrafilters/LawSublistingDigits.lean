module

public import Idempotent_Ultrafilters.LawSublistingCode
public import Idempotent_Ultrafilters.LawGraftNativeShape

/-! # Interleaved codes of projected sample and triple laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter
open Law (Sample JointFinite)

variable {C L : Listing} {f : ℕ → ℕ} {ν : ProbabilityMeasure Sample}
    {π : ProbabilityMeasure Triple} {A : Mask} {X : Set ℕ}


namespace Reindex

open Idempotent_Ultrafilters.Universe.Dyadic Circuit.Layout Circuit.Layout.Graft

variable {W : Set V} {g : ℕ → ℕ}

def weaveMap (f g : ℕ → ℕ) (i : ℕ) :=
  if i = twice (i/2) then twice (f (i/2)) else twice (g (i/2)) + 1

theorem weaveMap_even (f g : ℕ → ℕ) (i : ℕ) : weaveMap f g (i+i) = f i + f i := by
  change weaveMap f g (twice i) = _
  simp [weaveMap,Native.twice_half]
  rfl

theorem weaveMap_odd (f g : ℕ → ℕ) (i : ℕ) : weaveMap f g (i+i+1) = g i + g i + 1 := by
  change weaveMap f g (twice i + 1) = _
  simp [weaveMap,Native.odd_half]
  rfl

theorem weaveMap_mem (h : TransitiveZF W) (mf : MapCode W f) (mg : MapCode W g) :
    MapCode W (weaveMap f g) := by
  apply omegaGraph_of_term h
  have i := (Universe.first W 0).num h
  have a := half_term h i
  exact branch (Native.even_def h i) (twice_term h (i := fun v => f (num (v 0) / 2))
    (Diagonal.term h mf a)) ((twice_term h (i := fun v => g (num (v 0) / 2))
      (Diagonal.term h mg a)).succ h)

theorem sample_digits (f : ℕ → ℕ) :
    sampleDigits (weave numbers) ∘ pull f =
      Law.Cube.cut (weaveMap id f) ∘ sampleDigits (weave numbers) := by
  funext s i
  have e : i = twice (i/2) ∨ i = twice (i/2)+1 := by unfold twice; omega
  rcases e with e|e <;> rw [e] <;>
    simp only [Function.comp_apply,Law.Cube.cut,twice,weaveMap_even,weaveMap_odd,
      sampleDigits,weave_even,weave_odd] <;> rfl

theorem triple_digits (f : ℕ → ℕ) :
    tripleDigits numbers ∘ triple f =
      Law.Cube.cut (weaveMap (weaveMap id f) f) ∘ tripleDigits numbers := by
  funext z i
  have e : i = twice (i/2) ∨ i = twice (i/2)+1 := by unfold twice; omega
  rcases e with e|e <;> rw [e] <;>
    simp only [Function.comp_apply,Law.Cube.cut,twice,weaveMap_even,weaveMap_odd,
      tripleDigits_even,tripleDigits_odd]
  · exact congrFun (congrFun (sample_digits f) (Law.Orbit.first z)) _
  · rfl

theorem code_id (h : TransitiveZF W) : MapCode W id := by
  apply omegaGraph_of_term h
  exact (Universe.first W 0).num h

theorem sample_code (h : TransitiveZF W) (hc : InternalChoice W)
    (mν : Dyadic.code (ν.map (sampleDigits (weave numbers))) ∈ reals W)
    (mf : MapCode W f) :
    Dyadic.code ((ν.map (pull f)).map (sampleDigits (weave numbers))) ∈ reals W := by
  rw [Law.Cube.map_map _ (sampleDigits_measurable _) (continuous _).measurable,sample_digits,
    ← Law.Cube.map_map _ (Law.Cube.cut_measurable _) (sampleDigits_measurable _)]
  exact code_projection h hc mν (weaveMap_mem h (code_id h) mf)

theorem triple_code (h : TransitiveZF W) (hc : InternalChoice W)
    (mπ : Dyadic.code (π.map (tripleDigits numbers)) ∈ reals W) (mf : MapCode W f) :
    Dyadic.code ((π.map (triple f)).map (tripleDigits numbers)) ∈ reals W := by
  rw [Law.Cube.map_map _ (tripleDigits_continuous _).measurable
    (triple_continuous _).measurable,triple_digits,
    ← Law.Cube.map_map _ (Law.Cube.cut_measurable _) (tripleDigits_continuous _).measurable]
  exact code_projection h hc mπ (weaveMap_mem h (weaveMap_mem h (code_id h) mf) mf)

end Reindex

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
