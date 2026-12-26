module

public import Idempotent_Ultrafilters.PPoint
public import Idempotent_Ultrafilters.Prefix

/-!
# Decoders on general partitions

A row is a fibre of the map π.  Encoding a point n by (π n,n) lets us
use the same synchronized blocks without any choice of row enumerations.
The row argument does not require the fibres themselves to be infinite.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter Set Topology
open scoped Classical

/-- Samples are empty off finitely many rows and eventually constant on each row. -/
def FiniteSample (π : ℕ → ℕ) (A : Set ℕ) : Prop :=
  (π '' A).Finite ∧ ∀ i : ℕ,
    (A ∩ {n | π n = i}).Finite ∨ ({n | π n = i} \ A).Finite

def rowCode (π : ℕ → ℕ) (n : ℕ) := Nat.pair (π n) n

private theorem bit_tail (r : Row) {n : ℕ} (hn : r.1.length ≤ n) :
    bit r n = r.2 := by rw [bit, List.getElem?_eq_none hn, Option.getD_none]

theorem finite_sample (π : ℕ → ℕ) (a : Block) :
    FiniteSample π (rowCode π ⁻¹' sample a) := by
  have mem (n : ℕ) : n ∈ rowCode π ⁻¹' sample a ↔ bit (readRow a (π n)) n = true := by
    simp only [rowCode, mem_preimage, sample, mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · apply (finite_lt_nat a.length).subset
    rintro _ ⟨n,hn,rfl⟩
    have he := (mem n).mp hn
    by_contra h
    change ¬ π n < a.length at h
    simp [readRow, List.getElem?_eq_none (le_of_not_gt h), bit] at he
  · intro i
    let r := readRow a i
    cases hr : r.2 with
    | false =>
      left
      apply (finite_lt_nat r.1.length).subset
      rintro n ⟨hn, he⟩
      change π n = i at he
      by_contra h
      have e := (mem n).mp hn
      rw [he,bit_tail r (le_of_not_gt h),hr] at e
      contradiction
    | true =>
      right
      apply (finite_lt_nat r.1.length).subset
      rintro n ⟨he,hn⟩
      change π n = i at he
      by_contra h
      exact hn ((mem n).mpr (by rw [he,bit_tail r (le_of_not_gt h),hr]))

/-- In the absence of a row-finite member, the image ultrafilter sees
exactly the eventual row values. -/
theorem tail_rule_of_no_thinning (D : Ultrafilter ℕ) (π : ℕ → ℕ)
    (h : ¬ ∃ A ∈ D, ∀ i : ℕ, (A ∩ {n | π n = i}).Finite) :
    TailRule (fun A => rowCode π ⁻¹' A ∈ D) (D.map π) := by
  intro r
  have large : {n | (r (π n)).1.length ≤ n} ∈ D := by
    by_contra bad
    apply h
    refine ⟨_,Ultrafilter.compl_mem_iff_notMem.mpr bad,?_⟩
    intro i
    apply (finite_lt_nat (r i).1.length).subset
    rintro n ⟨hn, he⟩
    change π n = i at he
    exact lt_of_not_ge (show ¬ (r i).1.length ≤ n from he ▸ hn)
  change (∀ᶠ n in D, bit (r (rowCode π n).unpair.1) (rowCode π n).unpair.2 = true) ↔
    ∀ᶠ n in D, (r (π n)).2 = true
  apply eventually_congr
  filter_upwards [large] with n hn
  simp only [rowCode, Nat.unpair_pair, bit_tail (r (π n)) hn]

private def merge (π : ℕ → ℕ) (H : Queries) : Queries :=
  fun t A => if t.unpair.1 = 0 then {_n | rowCode π t.unpair.2 ∈ A}
    else H t.unpair.2 (rowCode π ⁻¹' A)

private def unpack (b : Bits) : Input :=
  (fun i => b (Nat.pair 0 i),fun i => b (Nat.pair 1 i))

private theorem unpack_answers (π : ℕ → ℕ) (H : Queries) (U : Ultrafilter ℕ) (A : Set ℕ) :
    unpack (answers U (merge π H) A) =
      (bits (rowCode π ⁻¹' A), answers U H (rowCode π ⁻¹' A)) := by
  apply Prod.ext
  · funext i
    rw [Bool.eq_iff_iff]
    simp only [unpack,answers,merge,Nat.unpair_pair,ite_true,decide_eq_true_eq,bits_true]
    exact eventually_const
  · funext i
    simp [unpack,answers,merge]

private theorem regular_decoder {Γ : Set Input} (hg : MeasurableSet Γ) :
    Regular fun b => unpack b ∈ Γ := by
  intro f hf
  let m := eventuallyMeasurableSpace (borel Input) (residual Input)
  have h (b : ℕ) : @Measurable Input Bits m _ (fun z i => f z (Nat.pair b i)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_bool
    exact hf _
  exact ((h 0).prodMk (h 1)) hg

/-- The common stabilization assumption is needed only on finite samples.
The Borel set may inspect both the original input and all ultrafilter answers. -/
theorem finite_rows {U D : Ultrafilter ℕ} (hu : Free U) (π : ℕ → ℕ)
    (hs : ∀ i : ℕ, {n | π n = i} ∉ D)
    (H : Queries) (hh : ∀ i, Reads (H i)) {X : Set ℕ} (hx : X ∈ U)
    (st : ∀ A, FiniteSample π A → ∀ i, ∃ b : Bool,
      ∀ᶠ n in atTop, n ∈ X → (n ∈ H i A ↔ b = true))
    {Γ : Set Input} (hg : MeasurableSet Γ)
    (he : ∀ A, A ∈ D ↔ (bits A, answers U H A) ∈ Γ) :
    ∃ A ∈ D, ∀ i : ℕ, (A ∩ {n | π n = i}).Finite := by
  by_contra hn
  have reads (i : ℕ) : Reads (merge π H i) := by
    unfold merge
    by_cases e : i.unpair.1 = 0
    · simp only [e,ite_true]
      exact Reads.preimage (fun _ => rowCode π i.unpair.2)
    · simp only [e,ite_false]
      exact (hh _).comp (Reads.preimage _)
  choose c hc using fun t i => st _ (finite_sample π t) i
  let flag (t : Block) (i : ℕ) : Bool := if i.unpair.1 = 0 then
    decide (rowCode π i.unpair.2 ∈ sample t) else c t i.unpair.2
  have stable (t : Block) (i : ℕ) :
      ∀ᶠ n in atTop, n ∈ X → (n ∈ merge π H i (sample t) ↔ flag t i = true) := by
    by_cases e : i.unpair.1 = 0
    · simp [merge,e,flag]
    · simpa only [merge,e,ite_false,flag] using hc t i.unpair.2
  let T : Test := ⟨merge π H,reads,flag,X,stable⟩
  have hf : Free (D.map π) := hs
  apply no_tail_decoder (T := T) hu hf (tail_rule_of_no_thinning D π hn) hx (regular_decoder hg)
  intro A
  exact (he _).trans (iff_of_eq (congrArg (· ∈ Γ) (unpack_answers π H U A).symm))

/-- Version with continuous truth tables, one for each input and output coordinate. -/
theorem finite_rows_continuous {U D : Ultrafilter ℕ} (hu : Free U) (π : ℕ → ℕ)
    (hs : ∀ i : ℕ, {n | π n = i} ∉ D)
    (H : ℕ → ℕ → Bits → Bool) (hh : ∀ i n, Continuous (H i n))
    {X : Set ℕ} (hx : X ∈ U)
    (st : ∀ A, FiniteSample π A → ∀ i, ∃ b : Bool,
      ∀ᶠ n in atTop, n ∈ X → H i n (bits A) = b)
    {Γ : Set Input} (hg : MeasurableSet Γ)
    (he : ∀ A, A ∈ D ↔ (bits A, fun i => decide ({n | H i n (bits A) = true} ∈ U)) ∈ Γ) :
    ∃ A ∈ D, ∀ i : ℕ, (A ∩ {n | π n = i}).Finite := by
  refine finite_rows hu π hs (fun i A => {n | H i n (bits A) = true})
    (fun i => reads_of_continuous (f := fun x n => H i n x) (continuous_pi (hh i)))
    hx ?_ hg he
  intro A hA i
  obtain ⟨b,hb⟩ := st A hA i
  refine ⟨b,hb.mono ?_⟩
  intro n hn hn'
  exact Bool.eq_iff_iff.mp (hn hn')

end Idempotent_Ultrafilters.Rows
