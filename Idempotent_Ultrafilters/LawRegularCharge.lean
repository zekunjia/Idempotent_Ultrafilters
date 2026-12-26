module

public import Idempotent_Ultrafilters.LawRegularFinite
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# Lifting an arbitrary coded probability to a ground charge

Truncate after n bits and put zero on all other coordinates. These
finite laws agree with the specified prefix masses up to depth n.
Compactness gives a single internally coded charge for every depth.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Mass Track MeasureTheory Set

variable {M : Set V} {H : V} {ν : CantorLaw}

private theorem truncated (h : TransitiveZF M) (mh : H ∈ M)
    (mν : code ν ∈ reals M) (n : ℕ) :
    ∃ w, Charge M (world M H) w ∧ ∀ c, size c ≤ n → w (shard M H c) = weight ν c := by
  let μ := ν.map (front n)
  let points (b : Fin n → Bool) := real {i | ∃ hi : i < n, b ⟨i,hi⟩ = true}
  have mem (b : Fin n → Bool) : points b ∈ world M H := by
    have fi : {i | ∃ hi : i < n, b ⟨i,hi⟩ = true}.Finite :=
      (finite_Iio n).subset (fun _ ⟨hi,_⟩ => hi)
    apply mem_internalPower.mpr
    refine ⟨mem_reals.mp (Two.finite_real h fi),?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_real_iff.mp hz
    exact nat_coords M H i
  have cut (b : Fin n → Bool) (k) : Cut M (fun _ : Env k =>
      (μ : Measure (Fin n → Bool)).real {b}) := by
    obtain ⟨c,_,a⟩ := word_exists b
    have eq : (μ : Measure (Fin n → Bool)).real {b} = weight ν c := by
      simp only [weight,measureReal_def,μ,ProbabilityMeasure.map_apply' _
        (front_measurable n).aemeasurable (measurableSet_singleton _)]
      rw [show {x | word c x} = front n ⁻¹' {b} from Set.ext a]
    rw [eq]
    exact weight_cut h mν (a := fun _ => c) (Term.param (nat_mem_model h c))
  refine ⟨_,Charge.finite_image h (world_mem h mh) (μ : Measure (Fin n → Bool)) points mem cut,?_⟩
  intro c le
  have eq : front n ⁻¹' {b | points b ∈ shard M H c} = {x | word c x} := by
    ext x
    change points (front n x) ∈ shard M H c ↔ _
    rw [shard,ZFSet.mem_sep,and_iff_right (mem _)]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [points,hi.trans_le le,front]
  unfold weight
  rw [measureReal_def,measureReal_def,← eq]
  exact congrArg ENNReal.toReal (ν.map_apply' (front_measurable n).aemeasurable
    (to_countable _).measurableSet)


theorem lift_charge (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    (mν : code ν ∈ reals M) :
    ∃ w, Charge M (world M H) w ∧ ∀ c, w (shard M H c) = weight ν c := by
  let P := fun a (w : V → ℝ) => w (shard M H (num a)) = weight ν (num a)
  have test {k} {a c : Env k → V} (ha : Term M a) (ct : Term M c) :
      Definable M fun v => P (a v) (tableWeight (world M H) (c v)) :=
    (tableWeight_cut h (Term.param (world_mem h mh)) ct (shard_term h mh (ha.num h))).eq
      (weight_cut h mν (ha.num h)) h
  have ok (F : V) (_ : F ⊆ ZFSet.omega) (fin : FiniteV F) :
      ∃ w, Charge M (world M H) w ∧ ∀ a ∈ F, P a w := by
    obtain ⟨n,le⟩ := (Set.Finite.image (fun a : V => size (num a)) fin).bddAbove
    obtain ⟨w,hw,ok⟩ := truncated h mh mν n
    exact ⟨w,hw,fun a ea => ok _ (le ⟨a,ea,rfl⟩)⟩
  obtain ⟨w,hw,all⟩ := Mass.compact (P := P) h hc h.infinity (world_mem h mh)
    (fun _ _ => Mass.Closed.eq_const (shard_mem h mh _) _) test ok
  exact ⟨w,hw,fun c => by simpa only [P,num_nat] using all _ (nat_mem_omega c)⟩

end Idempotent_Ultrafilters.Universe.Dyadic
