module

public import Idempotent_Ultrafilters.LawSublistingLaw
public import Idempotent_Ultrafilters.LawWindowRealize
public import Idempotent_Ultrafilters.LawRegularCharge

/-! # Internal availability of arbitrary coordinate projections

A code for the original law gives one charge computing all its
finite-dimensional distributions on the internal binary coordinates.
It therefore suffices that the map of indices belong to the model;
neither injectivity nor a uniform bound on its range is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Mass Track MeasureTheory Set
open Law.Cube
open scoped Classical

variable {W : Set V} {μ ν : CantorLaw} {f : ℕ → ℕ}

theorem equal_prefix_masses (e : ∀ k, weight μ k = weight ν k) : μ = ν := by
  have a (n) : μ.map (front n) = ν.map (front n) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_singleton
    intro b
    obtain ⟨k,_,h⟩ := word_exists b
    have d : {x | word k x} = front n ⁻¹' {b} := Set.ext h
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (front_measurable _) (measurableSet_singleton _),
      Measure.map_apply (front_measurable _) (measurableSet_singleton _),← d]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (e k)
  apply ext_fin
  intro J
  let n := J.sup id + 1
  let g (i : J) : Fin n := ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have b := congrArg (fun p : ProbabilityMeasure (Fin n → Bool) => marginal p g) (a n)
  simp only [marginal,map_map _ (cut_measurable _) (front_measurable _)] at b
  exact b

noncomputable def digitsAt (x : V) (i : ℕ) : Bool := Decidable.decide (nat i ∈ x)

theorem clopen_charge (h : TransitiveZF W) (hc : InternalChoice W)
    (mμ : code μ ∈ reals W) :
    ∃ w, Charge W (world W ∅) w ∧ ∀ A : Set (ℕ → Bool), IsClopen A →
      ZFSet.sep (fun x => digitsAt x ∈ A) (world W ∅) ∈ W →
      μ.toMeasure.real A = w (ZFSet.sep (fun x => digitsAt x ∈ A) (world W ∅)) := by
  obtain ⟨w,c,m⟩ := lift_charge h hc h.empty mμ
  obtain ⟨ρ,b⟩ := c.realize h (world_mem h h.empty) digitsAt
  have eq : ρ = μ := by
    apply equal_prefix_masses
    intro k
    have e : ZFSet.sep (fun x => digitsAt x ∈ {x | word k x}) (world W ∅) = shard W ∅ k := by
      simp [word,digitsAt,shard]
    exact (b _ (word_clopen k) (e.symm ▸ shard_mem h h.empty k)).trans
      ((congrArg w e).trans (m k))
  exact ⟨w,c,eq ▸ b⟩

noncomputable def projected (W : Set V) (f : ℕ → ℕ) (k : ℕ) :=
  ZFSet.sep (fun x => ∀ i < size k, nat (f i) ∈ x ↔ entry k i = 1) (world W ∅)

theorem projected_term (h : TransitiveZF W) (mf : MapCode W f)
    {n} {k : Env n → ℕ} (hk : Number W k) : Term W fun u => projected W f (k u) := by
  apply (Term.param (world_mem h h.empty)).comprehend h
  apply allNat h
  have i := (first W (n+1)).num h
  refine ((i.mem (size_def h hk.lift.lift)).congr fun _ _ => nat_mem).imp ?_
  exact ((Diagonal.term h mf i).mem (first W n).weaken).iff
    (((entry_def h hk.lift.lift i).eq (Term.param (nat_mem_model h 1))).congr
      fun _ _ => nat_inj.eq_iff)

theorem code_projection (h : TransitiveZF W) (hc : InternalChoice W)
    (mμ : code μ ∈ reals W) (mf : MapCode W f) : code (μ.map (cut f)) ∈ reals W := by
  obtain ⟨w,c,a⟩ := clopen_charge h hc mμ
  have e (k : ℕ) : weight (μ.map (cut f)) k = w (projected W f k) := by
    have u : Continuous (cut f) := continuous_pi fun i => continuous_apply (f i)
    have b := word_clopen k
    have p := projected_term h mf (k := fun _ : Env 0 => k) (Term.param (nat_mem_model h k))
    have eq : ZFSet.sep (fun x => digitsAt x ∈ cut f ⁻¹' {x | word k x}) (world W ∅) =
        projected W f k := by simp [word,digitsAt,projected,cut]
    rw [weight,measureReal_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply u.measurable (Law.Cube.measurable b)]
    rw [← eq]
    exact a _ (b.preimage u) (eq.symm ▸ p.closed Fin.elim0 (fun i => Fin.elim0 i))
  apply code_of_comparisons h
  intro n k i j hk hi hj
  simp only [e]
  exact (c.coded (projected_term h mf hk)).lower id hi hj

end Idempotent_Ultrafilters.Universe.Dyadic
