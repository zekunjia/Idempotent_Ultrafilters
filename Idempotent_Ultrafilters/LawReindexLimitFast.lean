module

public import Idempotent_Ultrafilters.MassObserveLimit
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseThin

/-!
# Summably accurate approximations indexed in the ground model

Selection is made from the internal cuts for event volumes, without
consulting the (possibly external) interpretations on the sheet space.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter
open scoped Topology

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {d : System N W v R} {s : V} {A : Set (Sheet d.B)}

theorem Meaning.fast (h : d.Meaning s A) {P : ℕ → Set (Sheet d.B)}
    (e : ∀ i, d.Meaning (constant (readAt s i)) (P i)) :
    ∃ g : ℕ → ℕ, Unary N g ∧ ∀ n,
      d.law.toMeasure.real ((A \ P (g n)) ∪ (P (g n) \ A)) ≤ (1 / 2 : ℝ) ^ n := by
  let a := fun i => constant (readAt s i)
  let D := fun i => volume d.w (Mass.diff s (a i)) + volume d.w (Mass.diff (a i) s)
  let T := fun n i : ℕ => n ≤ i ∧ D i < frac 1 (2 ^ n)
  have z := d.model
  have u : Stream d.stage.C d.w s := h.event.2
  have t : Tendsto D atTop (𝓝 0) := by
    simpa only [D,a,zero_add] using (u.diff_constant z d.stage.alg d.charge).add
      (u.constant_diff z d.stage.alg d.charge)
  have ex (n : ℕ) : ∃ i, T n i := by
    have p : 0 < frac 1 (2 ^ n) := by unfold frac; positivity
    exact ((eventually_ge_atTop n).and (t.eventually (gt_mem_nhds p))).exists
  have test : Diagonal.BinaryTest N T := by
    intro k n i mn mi
    have ms : Term N (fun _ : Env k => s) := Term.param h.event.1
    have ma := constant_term z (ms.readAt mi z)
    have q := mass_internal z d.stage.alg d.charge (diff_term z ms ma)
    have p := mass_internal z d.stage.alg d.charge (diff_term z ma ms)
    have two : Number N (fun _ : Env k => 2) := Term.param (nat_mem_model z 2)
    have one : Number N (fun _ : Env k => 1) := Term.param (nat_mem_model z 1)
    apply (Diagonal.le mn mi).and
    apply ((q.add p z).lt (Cut.fraction z one (exponentiation z two mn)) z).congr
    intro w _
    have ea : Stream d.stage.C d.w (a (i w)) := (e (i w)).event.2
    rw [(u.diff ea z d.stage.alg d.charge).mass_eq,(ea.diff u z d.stage.alg d.charge).mass_eq]
  refine ⟨Diagonal.pick ex,fun m => Diagonal.least z test ex m,fun n => ?_⟩
  let i := Diagonal.pick ex n
  refine (measureReal_union_le _ _).trans ?_
  rw [(h.diff (e i)).volume_eq,((e i).diff h).volume_eq]
  apply (Diagonal.pick_spec ex n).2.le.trans
  simp only [frac,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem Meaning.fast_ae (h : d.Meaning s A) {P : ℕ → Set (Sheet d.B)}
    (e : ∀ i, d.Meaning (constant (readAt s i)) (P i)) :
    ∃ g : ℕ → ℕ, Unary N g ∧
      ∀ᵐ y ∂d.law.toMeasure, ∀ᶠ n in atTop, y ∈ P (g n) ↔ y ∈ A := by
  obtain ⟨g,mg,b⟩ := h.fast e
  let μ := d.law.toMeasure
  let U := fun n => (A \ P (g n)) ∪ (P (g n) \ A)
  have fin : ∑' i, μ (U i) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum
      (g := fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ?_) ?_)
    · intro i
      change μ (U i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ i)
      rw [← ofReal_measureReal (measure_ne_top μ (U i))]
      exact ENNReal.ofReal_le_ofReal (b i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top
  refine ⟨g,mg,?_⟩
  filter_upwards [ae_eventually_notMem fin] with y hy
  filter_upwards [hy] with n hn
  exact ⟨fun p => by_contra fun a => hn (.inr ⟨p,a⟩),
    fun a => by_contra fun p => hn (.inl ⟨a,p⟩)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
