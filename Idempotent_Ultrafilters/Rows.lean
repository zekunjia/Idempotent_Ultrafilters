module

public import Idempotent_Ultrafilters.Dense
public import Idempotent_Ultrafilters.Reduction

/-!
# Realizing finite row patterns

A block fixes entire rows, including their eventual values. Finite samples
are only tests on the paired coordinates: extending a block to match such
a test leaves the tails of its new rows free. Along a growing chain the
tails determine the outer ultrafilter decision.
-/

@[expose] public section

open Filter List

namespace Idempotent_Ultrafilters.Rows

/-- A row takes its last component as the default after the finite pattern. -/
def bit (r : Row) (j : ℕ) : Bool := r.1[j]?.getD r.2

/-- Unspecified rows are identically false. -/
def readRow (a : Block) (i : ℕ) : Row := a[i]?.getD ([], false)

def sample (a : Block) : Set ℕ :=
  {k | bit (readRow a k.unpair.1) k.unpair.2 = true}

theorem readRow_eq {a : Block} {i : ℕ} (h : i < a.length) :
    readRow a i = a[i] := by
  simp [readRow, getElem?_eq_getElem h]

theorem readRow_prefix {a b : Block} (hab : a <+: b) {i : ℕ} (hi : i < a.length) :
    readRow b i = readRow a i := by
  rw [readRow_eq (hi.trans_le hab.length_le), readRow_eq hi, hab.getElem hi]

private def fill (r : Row) (k : ℕ) (d : Bool) : Row :=
  (List.ofFn fun j : Fin k => bit r j, d)

private theorem bit_fill {j k : ℕ} (h : j < k) (r : Row) (d : Bool) :
    bit (fill r k d) j = bit r j := by
  have hj : j < (fill r k d).1.length := by simpa [fill]
  rw [bit, getElem?_eq_getElem hj]
  simp [fill]

/-- Fix a longer block with the desired tails while preserving the first
k paired bits of a specified test in every further extension. -/
theorem extend_sample {a t : Block} {x : Bits} (ha : Fits a x) (hat : a <+: t) (k : ℕ) :
    ∃ b : Block, a <+: b ∧ Fits b x ∧ k ≤ b.length ∧
      ∀ d : Block, b <+: d → ∀ i, i < k → (i ∈ sample d ↔ i ∈ sample t) := by
  let more : Block := List.ofFn fun n : Fin k =>
    fill (readRow t (a.length + n)) k (x (a.length + n))
  have hk : k ≤ (a ++ more).length := by simp [more]
  refine ⟨a ++ more, prefix_append _ _, ?_, hk, ?_⟩
  · intro i hi
    by_cases hi' : i < a.length
    · rw [getElem_append_left hi']
      exact ha i hi'
    · have hle := le_of_not_gt hi'
      rw [getElem_append_right hle]
      simp [more, fill, Nat.add_sub_of_le hle]
  · intro d hd i hi
    have hr := (Nat.unpair_left_le i).trans_lt hi
    have hc := (Nat.unpair_right_le i).trans_lt hi
    change bit (readRow d i.unpair.1) i.unpair.2 = true ↔
      bit (readRow t i.unpair.1) i.unpair.2 = true
    rw [readRow_prefix hd (hr.trans_le hk)]
    by_cases hi' : i.unpair.1 < a.length
    · rw [readRow_prefix (prefix_append a more) hi', readRow_prefix hat hi']
    · have hle := le_of_not_gt hi'
      rw [readRow_eq (hr.trans_le hk), getElem_append_right hle]
      simp [more, Nat.add_sub_of_le hle, bit_fill hc]

private theorem all_prefixes {a : ℕ → Block} (hm : ∀ n, a n <+: a (n + 1))
    {i j : ℕ} (h : i ≤ j) : a i <+: a j := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (hm _)

private theorem bit_mem {W : Ultrafilter ℕ} (hf : Free W) (r : Row) :
    {j | bit r j = true} ∈ W ↔ r.2 = true := by
  have h : (∀ᶠ j in W, bit r j = true) ↔ ∀ᶠ _j : ℕ in W, r.2 = true := by
    refine eventually_congr ?_
    filter_upwards [hf.tail r.1.length] with j hj
    rw [bit, getElem?_eq_none hj, Option.getD_none]
  exact h.trans eventually_const

/-- The value of the predicate on rowwise eventually constant sets
depends only on the set of rows which are eventually true. -/
def TailRule (D : Set ℕ → Prop) (V : Ultrafilter ℕ) : Prop :=
  ∀ r : ℕ → Row, D {k | bit (r k.unpair.1) k.unpair.2 = true} ↔
    {i | (r i).2 = true} ∈ V

theorem tensor_rule (V : Ultrafilter ℕ) {W : Ultrafilter ℕ} (hw : Free W) :
    TailRule (fun A => A ∈ tensor V W) V := by
  intro r
  change {i | {j | bit (r (Nat.pair i j).unpair.1) (Nat.pair i j).unpair.2 = true}
    ∈ W} ∈ V ↔ _
  simp only [Nat.unpair_pair, bit_mem hw]

/-- A coherent sequence of blocks gives one subset of the paired naturals.
The same subset works for all predicates satisfying the tail rule. -/
theorem realize {a : ℕ → Block} {x : Bits}
    (hm : ∀ n, a n <+: a (n+1)) (hl : ∀ n, n ≤ (a n).length)
    (hx : ∀ n, Fits (a n) x) :
    ∃ A : Set ℕ, (∀ D V, TailRule D V →
      (D A ↔ {i | x i = true} ∈ V)) ∧
      ∀ n k : ℕ, k < (a n).length → (k ∈ A ↔ k ∈ sample (a n)) := by
  let r : ℕ → Row := fun i => readRow (a (i+1)) i
  have hr (n i : ℕ) (hi : i < (a n).length) : r i = readRow (a n) i := by
    rcases le_total n (i+1) with h | h
    · exact readRow_prefix (all_prefixes hm h) hi
    · exact (readRow_prefix (all_prefixes hm h) (hl (i+1))).symm
  have htail (i : ℕ) : (r i).2 = x i := by
    dsimp [r]
    rw [readRow_eq (show i < (a (i+1)).length from hl (i+1))]
    exact hx _ _ _
  refine ⟨{k | bit (r k.unpair.1) k.unpair.2 = true}, ?_, ?_⟩
  · intro D V hd
    simpa only [htail] using hd r
  · intro n k hk
    change bit (r k.unpair.1) k.unpair.2 = true ↔ _
    rw [hr n _ ((Nat.unpair_left_le k).trans_lt hk)]
    rfl

end Idempotent_Ultrafilters.Rows
