module

public import Idempotent_Ultrafilters.Selective
public import Mathlib.Data.Finset.Max

/-!
# Finite tests for a continuous existential readout

For a finite support, require earlier witness coordinates to be bounded by
later support elements. Selectivity can arrange these bounds for an actual
witness. Conversely, along any large set all witness coordinates are eventually
bounded, and the finite approximations admit a simultaneous ultrafilter limit.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set Topology
open scoped Classical

namespace Tests

def Bounded (s : Finset ℕ) (x : Witness) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ k ≤ i, x k ≤ j

def Pass (Ξ : Bits × Witness → Bits) (s : Finset ℕ) (a : Bits) : Prop :=
  ∃ b x, Bounded s x ∧ (∀ i ∈ s, ∀ k ≤ i, b k = true → a k = true) ∧
    ∀ i ∈ s, Ξ (b,x) i = true

noncomputable def test (Ξ : Bits × Witness → Bits) (s : Finset ℕ) (a : Bits) : Bool :=
  decide (Pass Ξ s a)

variable {Ξ : Bits × Witness → Bits} {s : Finset ℕ} {a b : Bits}
  {p v : Ultrafilter ℕ} {H : Set ℕ}

theorem test_iff : test Ξ s a = true ↔ Pass Ξ s a := decide_eq_true_iff

theorem Pass.mono (h : Pass Ξ s a) (he : ∀ i ∈ s, ∀ k ≤ i, a k = true → b k = true) :
    Pass Ξ s b := by
  obtain ⟨c,x,hx,hc,ht⟩ := h
  exact ⟨c,x,hx,fun i hi k hk hck => he i hi k hk (hc i hi k hk hck),ht⟩

theorem test_mono (Ξ : Bits × Witness → Bits) (s : Finset ℕ) : Monotone (test Ξ s) := by
  intro a b hab
  rw [Bool.le_iff_imp]
  exact fun ha => test_iff.mpr ((test_iff.mp ha).mono fun _ _ k _ => Bool.le_iff_imp.mp (hab k))

theorem test_cont (Ξ : Bits × Witness → Bits) (s : Finset ℕ) : Continuous (test Ξ s) := by
  obtain ⟨n, hn⟩ := s.bddAbove
  refine continuous_def.mpr fun V _ => isOpen_iff_forall_mem_open.mpr fun a ha => ?_
  refine ⟨PiNat.cylinder a (n+1), ?_, PiNat.isOpen_cylinder (fun _ => Bool) _ _,
    PiNat.self_mem_cylinder _ _⟩
  intro b hb
  have he (i) (hi : i ∈ s) (k) (hk : k ≤ i) : b k = a k :=
    PiNat.mem_cylinder_iff.mp hb k (Nat.lt_succ_of_le (hk.trans (hn hi)))
  have ht : test Ξ s b = test Ξ s a := by
    rw [Bool.eq_iff_iff, test_iff, test_iff]
    exact ⟨fun h => h.mono fun i hi k hk h' => (he i hi k hk).symm.trans h',
      fun h => h.mono fun i hi k hk h' => (he i hi k hk).trans h'⟩
  change test Ξ s b ∈ V
  rw [ht]
  exact ha

theorem pass_large (hp : IsSelective p) {x : Witness} (h : supp (Ξ (a,x)) ∈ p) :
    ∃ H ∈ p, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ H → Pass Ξ s a := by
  let P (i : ℕ) := {j | ∀ k ∈ Finset.range (i+1), x k ≤ j}
  have hP (i : ℕ) : P i ∈ p :=
    (eventually_all_finset _).mpr fun k _ => hp.1.tail (x k)
  obtain ⟨H, hH, hh⟩ := hp.diagonal P hP
  refine ⟨_, inter_mem hH h, fun s hs =>
    ⟨a,x,?_,fun _ _ _ _ => id,fun i hi => (hs hi).2⟩⟩
  exact fun i hi j hj hij k hk =>
    hh i (hs hi).1 j (hs hj).1 hij k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Exhaust a large support by finite sets. -/
noncomputable def initial (H : Set ℕ) (n : ℕ) := (Finset.range (n+1)).filter (· ∈ H)

theorem initial_sub (H : Set ℕ) (n : ℕ) : (initial H n : Set ℕ) ⊆ H :=
  fun _ h => (Finset.mem_filter.mp h).2

private theorem in_initial (hp : Free p) {i : ℕ} (hi : i ∈ H) :
    ∀ᶠ n in p, i ∈ initial H n := by
  have h : ∀ᶠ n in p, i ≤ n := hp.tail i
  exact h.mono fun _ hn => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hi⟩

theorem bit_limit (p : Ultrafilter ℕ) (A : ℕ → Bits) :
    ∃ a : Bits, ∀ i, ∀ᶠ n in p, A n i = a i := by
  have h (i : ℕ) : ∃ b : Bool, ∀ᶠ n in p, A n i = b :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨_, rfl⟩)
  choose a ha using h
  exact ⟨a, ha⟩

private theorem witness_limit (hp : Free p) (hH : H ∈ p) {z : ℕ → Witness}
    (hz : ∀ n, Bounded (initial H n) (z n)) :
    ∃ x : Witness, ∀ k, ∀ᶠ n in p, z n k = x k := by
  have h (k : ℕ) : ∃ b, ∀ᶠ n in p, z n k = b := by
    obtain ⟨i, hi, hki⟩ := Ultrafilter.nonempty_of_mem (inter_mem hH (hp.tail k))
    obtain ⟨j, hj, hij⟩ := Ultrafilter.nonempty_of_mem (inter_mem hH (hp.tail (i+1)))
    have he : ∀ᶠ n in p, ∃ b ∈ Iic j, z n k = b := by
      filter_upwards [in_initial hp hi, in_initial hp hj] with n hin hjn
      exact ⟨_, hz n i hin j hjn hij k hki, rfl⟩
    obtain ⟨b, _, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iic j)).mp he
    exact ⟨b,hb⟩
  choose x hx using h
  exact ⟨x,hx⟩

/-- If compatible finite tests hold along a large support, even with
varying inputs and witnesses, their limiting input is accepted. -/
theorem pass_limit (hp : Free p) (hH : H ∈ p) (hc : Continuous Ξ)
    (hv : ∀ b, supp b ∈ v ↔ ∃ x, supp (Ξ (b,x)) ∈ p)
    {A : ℕ → Bits} (ha : ∀ k, ∀ᶠ n in p, A n k = a k)
    (h : ∀ n, Pass Ξ (initial H n) (A n)) : supp a ∈ v := by
  choose B z hz hle htest using h
  obtain ⟨b,hb⟩ := bit_limit p B
  obtain ⟨x,hx⟩ := witness_limit hp hH hz
  have hsub : supp b ⊆ supp a := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := Ultrafilter.nonempty_of_mem (inter_mem hH (hp.tail k))
    obtain ⟨n, hin, hbn, han⟩ :=
      ((in_initial hp hi).and ((hb k).and (ha k))).exists
    exact han.symm.trans (hle n i hin k hki (hbn.trans hk))
  have tb : Tendsto B p (𝓝 b) := tendsto_pi_nhds.mpr
    (fun k => tendsto_nhds_of_eventually_eq (hb k))
  have tx : Tendsto z p (𝓝 x) := tendsto_pi_nhds.mpr
    (fun k => tendsto_nhds_of_eventually_eq (hx k))
  have tout := hc.continuousAt.tendsto.comp (tb.prodMk_nhds tx)
  refine mem_of_superset ((hv b).mpr ⟨x, mem_of_superset hH ?_⟩) hsub
  intro i hi
  have hi' : ∀ᶠ n in p, Ξ (B n,z n) i = Ξ (b,x) i :=
    (tendsto_pi_nhds.mp tout i).eventually
      ((isOpen_discrete {Ξ (b,x) i}).eventually_mem rfl)
  obtain ⟨n, hn, he⟩ := ((in_initial hp hi).and hi').exists
  exact he.symm.trans (htest n i hn)

end Tests

end Idempotent_Ultrafilters.Selective
