module

public import Idempotent_Ultrafilters.RegularLebesgueLevels
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-! # Internal countable selection of two-sided compact approximants

The choice predicate compares natural numbers, not ambient real
parameters. At index j the uncovered mass is bounded by 1/(j+1).
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set

variable {M : Set V} {A : Mixed.Family}

def valid (M : Set V) (A : Mixed.Family) (z : V) (b : Bool) :=
  ∀ X ∈ reals M,
    ((∀ n, fits (side M z b) n X) → real X ∈ PairProjection.part b z) ∧
    (real X ∈ PairProjection.part b z → (X ∈ A ↔ b = true))

def enough (M : Set V) (A : Mixed.Family) (j : ℕ) (z : V) :=
  (∀ b, valid M A z b) ∧
  ∀ n, j * 2^n < (live (side M z) n).card * (j+1)

theorem valid_def (h : TransitiveZF M) (ma : family A ∈ M)
    {k : ℕ} {z : Env k → V} (hz : Term M z) (b : Bool) :
    Definable M fun v => valid M A (z v) b := by
  unfold valid
  apply FilterTest.forallReal h
  have x := (first M k).toReal h
  have e := x.mem (coord h hz b).weaken
  have w := (x.mem (Term.param ma)).congr (Q := fun v => asReal (v 0) ∈ A)
    fun _ _ => mem_family
  apply Definable.and
  · apply Definable.imp _ e
    apply allNat h
    exact fits_def h hz.weaken.weaken b ((first M (k+1)).num h) x.weaken
  · apply e.imp
    cases b
    · simpa using w.neg
    · simpa using w

theorem enough_def (h : TransitiveZF M) (ma : family A ∈ M) :
    Definable M (fun v : Env 2 => enough M A (num (v 0)) (v 1)) := by
  unfold enough
  have z := Term.var M (1 : Fin 2)
  apply Definable.and
  · simp only [Bool.forall_bool]
    exact (valid_def h ma z false).and (valid_def h ma z true)
  apply allNat h
  have j := ((first M 1).num h).lift
  have n := (first M 2).num h
  have d := exponentiation h (f := fun _ => 2) (Term.param (nat_mem_model h 2)) n
  exact ((times h j d).mem (times h (live_number h z.weaken n) (j.succ h))).congr
    fun _ _ => nat_mem

theorem threshold (K : Bool → Mixed.Family) (j n : ℕ) :
    j * 2^n < (live K n).card * (j+1) ↔ 1 - Mass.frac 1 j < density K n := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have e : 1 - Mass.frac 1 j = (j : ℝ) / (j+1) := by
    rw [Mass.frac,Nat.cast_one,eq_div_iff hj.ne',sub_mul,one_mul,div_mul_cancel₀ _ hj.ne',
      add_sub_cancel_right]
  rw [e,density,div_lt_div_iff₀ hj (by positivity)]
  norm_cast

theorem obtain_sequence (h : TransitiveZF M) (dc : DependentChoice M)
    (ma : family A ∈ M) (r : Regular M A) :
    ∃ s : ℕ → V, omegaGraph s ∈ M ∧ ∀ j, enough M A j (s j) := by
  apply choose_sequence h dc (enough_def h ma)
  intro j
  obtain ⟨K,c,f,a⟩ := r (Mass.frac 1 j) (by unfold Mass.frac; positivity)
  let z := ZFSet.pair (family (K false)) (family (K true))
  have e (b : Bool) : PairProjection.part b z = family (K b) := by
    cases b
    · exact leftPart_pair ..
    · exact rightPart_pair ..
  refine ⟨z,ordered_mem h (c false).1 (c true).1,?_,?_⟩
  · intro b X mx
    simp only [side,e,mem_family]
    exact ⟨fun q => (c b).2.2 X mx (fun n =>
      (q n).imp fun _ t => ⟨t.1.2,t.2⟩),f b X⟩
  · have eq : side M z = K := by
      funext b
      ext X
      simp only [side,e,mem_ofPred_eq,mem_family]
      exact and_iff_right_of_imp (fun m => (c b).2.1 m)
    rw [eq]
    exact fun n => (threshold K j n).mpr (a n)

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
