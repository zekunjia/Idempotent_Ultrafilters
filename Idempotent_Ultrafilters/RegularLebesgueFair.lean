module

public import Idempotent_Ultrafilters.RegularLebesgueBodies
public import Idempotent_Ultrafilters.FairMask
public import Idempotent_Ultrafilters.MassApproxStable

/-! # The dyadic counts compute the actual independent fair-coin measure -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open MeasureTheory Set Filter
open scoped Topology

noncomputable abbrev coin : Measure (ℕ → Bool) := Law.fair.toMeasure

theorem weights_fair : weights Law.fair = uniform := by
  funext n b
  let y : ℕ → Bool := fun i => if hi : i < n then b ⟨i,hi⟩ else false
  have e : front n ⁻¹' {b} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {y i}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_range,
      funext_iff]
    constructor
    · intro t i hi
      simpa only [y,dite_eq_left hi] using (show x i = b ⟨i,hi⟩ from t ⟨i,hi⟩)
    · intro t i
      simpa only [y,dite_eq_left i.isLt] using! t i i.isLt
  unfold weights uniform
  rw [measureReal_def,e]
  change (Measure.infinitePi (fun _ : ℕ => Law.bitLaw) _).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (y i))]
  simp only [Law.fair_bit,Finset.prod_const,Finset.card_range,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,one_div]

theorem density_limit (K : Bool → Mixed.Family) :
    Tendsto (density K) atTop (𝓝 (coin.real (body (K false) ∪ body (K true)))) := by
  simpa only [weights_fair,uniform,Finset.sum_const,nsmul_eq_mul,mul_one_div,density]
    using! body_mass Law.fair K

variable {M : Set V} {A : Mixed.Family} {s : ℕ → V}

def core (M : Set V) (z : V) (b : Bool) := body (side M z b)

def uncovered (M : Set V) (z : V) := (core M z false ∪ core M z true)ᶜ

theorem bound {j : ℕ} {z : V} (e : enough M A j z) :
    coin.real (uncovered M z) ≤ Mass.frac 1 j := by
  have d := ge_of_tendsto' (density_limit (side M z)) fun n =>
    ((threshold _ j n).mp (e.2 n)).le
  rw [uncovered,core,core,probReal_compl_eq_one_sub ((body_compact _).union (body_compact _)).measurableSet]
  exact sub_le_comm.mp d

theorem hull_open_inter (M : Set V) (s : ℕ → V) (b : Bool) :
    IsGδ (hull M s b)ᶜ := by
  rw [hull,compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun _ => (body_compact _).isClosed.isOpen_compl

theorem gap_null (e : ∀ j, enough M A j (s j)) :
    coin ((hull M s false)ᶜ \ hull M s true) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto' Mass.tendsto_frac_one
  intro j
  refine (measureReal_mono ?_).trans (bound (e j))
  rintro x ⟨a,b⟩ (u | v)
  · exact a (mem_iUnion.mpr ⟨j,u⟩)
  · exact b (mem_iUnion.mpr ⟨j,v⟩)

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
