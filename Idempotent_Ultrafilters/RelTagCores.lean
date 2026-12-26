module

public import Idempotent_Ultrafilters.RelTagClass
public import Idempotent_Ultrafilters.RelTagMass
public import Idempotent_Ultrafilters.LawRegularIntersection

/-! # Compact sign cores from internal regularity and reflected samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

open Idempotent_Ultrafilters.Universe.Dyadic
variable {f} {F : Words.Family} {ν : ProbabilityMeasure Sample}

def Reflects (M : Set V) (f : ℕ → ℕ) (F : Words.Family) (ν : ProbabilityMeasure Sample) :=
  ∀ L, Dyadic.Closed M L → ν.toMeasure (samples (weave numbers) L) ≠ 0 →
    ∃ z ∈ samples (weave numbers) L, ∃ b, raw z ∈ good M f F b

theorem Reflects.cores (ref : Reflects M f F ν) (h : TransitiveZF M) (hc : InternalChoice M)
    (reg : ∀ b, TwoCores M (weave numbers) ν (good M f F b) (1/4)) :
    ∃ J, (∀ b, Dyadic.Closed M (J b)) ∧ Correct M f J F ∧
      1 / 2 < ν.toMeasure.real (combined J) := by
  unfold TwoCores at reg
  choose K cl cp tr sign dis prob using reg
  let L := K false false ∩ K true false
  have eq : samples (weave numbers) (K false false) ∩ samples (weave numbers) (K true false) =
      samples (weave numbers) L := by
    unfold L samples
    rw [(cl false false).body_inter (cl true false) h hc]
    rfl
  have zero : ν.toMeasure (samples (weave numbers) L) = 0 := by
    by_contra ne
    obtain ⟨z,hz,b,g⟩ := ref L ((cl false false).inter (cl true false) h) ne
    have m : raw z ∈ reals M := g.1
    have q : z ∈ samples (weave numbers) (K b false) := by
      rw [← eq] at hz
      cases b
      · exact hz.1
      · exact hz.2
    exact Bool.false_ne_true ((sign b false _ ((tr b false z m).mp q)).mp g)
  refine ⟨fun b => K b true,fun b => cl b true,?_,?_⟩
  · intro b z t Y my a
    exact ((good_iff b).mp ((sign b true _ t).mpr rfl)).2.2 Y my a
  · exact large (cp true true).measurableSet (cp true false).measurableSet
      (prob false) (prob true) (by rw [eq]; exact zero)

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
