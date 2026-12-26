module

public import Idempotent_Ultrafilters.CategoryHierarchy

/-!
# Complementary branches through an array of cylinders

For each row, first extend the current prefix with ones to meet that row.
Then extend the complement of this longer prefix with ones to meet the same
row on the opposite side. The nested prefixes converge to a single set.
This argument uses only the array of cylinders, without a category theorem.
-/

@[expose] public section

open Set Filter

namespace Idempotent_Ultrafilters.Cantor

namespace Diagonal

/-- Fill all coordinates beyond the finite prefix with ones. -/
def pad (s : Set ℕ) (k : ℕ) : Set ℕ := {i | i < k → i ∈ s}

theorem agrees (s : Set ℕ) (k : ℕ) : pad s k ∈ cylinder s k :=
  fun _ h => ⟨fun a => a h, fun a _ => a⟩

abbrev Prefix := Set ℕ × ℕ

def Extends (p q : Prefix) : Prop := p.2 ≤ q.2 ∧ q.1 ∈ cylinder p.1 p.2

theorem Extends.trans {p q r : Prefix} (h : Extends p q) (g : Extends q r) :
    Extends p r :=
  ⟨le_trans h.1 g.1, fun i hi => (g.2 i (lt_of_lt_of_le hi h.1)).trans (h.2 i hi)⟩

variable (s : ℕ → ℕ → Set ℕ) (k : ℕ → ℕ → ℕ)

/-- A single row fixes witnesses on both sides throughout a smaller cylinder. -/
theorem step (i : ℕ) (p : Prefix)
    (cover : ∀ t m, ∃ j, pad t m ∈ cylinder (s i j) (k i j)) :
    ∃ q : Prefix, Extends p q ∧ p.2 < q.2 ∧
      ∀ x ∈ cylinder q.1 q.2,
        (∃ j, x ∈ cylinder (s i j) (k i j)) ∧
        (∃ j, xᶜ ∈ cylinder (s i j) (k i j)) := by
  let a := pad p.1 p.2
  obtain ⟨j, hj⟩ := cover p.1 p.2
  let m := max p.2 (k i j)
  let b := pad aᶜ m
  obtain ⟨l, hl⟩ := cover aᶜ m
  let n := max m (k i l) + 1
  have hp : p.2 ≤ m := le_max_left _ _
  have hjm : k i j ≤ m := le_max_right _ _
  have hmn : m < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hln : k i l < n := Nat.lt_succ_of_le (le_max_right _ _)
  have he : bᶜ ∈ cylinder a m := by
    intro t ht
    exact (not_congr (agrees aᶜ m t ht)).trans not_not
  refine ⟨(bᶜ, n), ⟨(le_trans hp hmn.le), ?_⟩, lt_of_le_of_lt hp hmn, ?_⟩
  · intro t ht
    exact (he t (lt_of_lt_of_le ht hp)).trans (agrees p.1 p.2 t ht)
  · intro x hx
    refine ⟨⟨j, ?_⟩, ⟨l, ?_⟩⟩
    · intro t ht
      have ht' := lt_of_lt_of_le ht hjm
      exact (hx t (lt_trans ht' hmn)).trans ((he t ht').trans (hj t ht))
    · intro t ht
      exact (not_congr (hx t (lt_trans ht hln))).trans (not_not.trans (hl t ht))

/-- A bit at position n has stabilized by the end of round n. -/
theorem limit_cylinder (seq : ℕ → Prefix)
    (hf : ∀ n, Extends (seq n) (seq (n+1))) (hlt : ∀ n, (seq n).2 < (seq (n+1)).2)
    (n : ℕ) : {t | t ∈ (seq (t+1)).1} ∈ cylinder (seq n).1 (seq n).2 := by
  have inc (m n : ℕ) (hmn : m ≤ n) : Extends (seq m) (seq n) := by
    induction hmn with
    | refl => exact ⟨le_rfl, fun _ _ => Iff.rfl⟩
    | @step n _ ih => exact ih.trans (hf n)
  have len (n : ℕ) : n ≤ (seq n).2 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact lt_of_le_of_lt ih (hlt n)
  intro t ht
  rcases le_total n (t+1) with h|h
  · exact (inc _ _ h).2 t ht
  · exact ((inc _ _ h).2 t (len (t+1))).symm

end Diagonal

open Diagonal

/-- Each row must cover the cofinite sets. No effectivity or common bound
on the lengths of the cylinders is required. -/
theorem complementary_branches (s : ℕ → ℕ → Set ℕ) (k : ℕ → ℕ → ℕ)
    (cover : ∀ i t m, ∃ j, pad t m ∈ cylinder (s i j) (k i j)) :
    ∃ x : Set ℕ, ∀ i, (∃ j, x ∈ cylinder (s i j) (k i j)) ∧
      (∃ j, xᶜ ∈ cylinder (s i j) (k i j)) := by
  choose f hf hlt hw using fun i p => step s k i p (cover i)
  let seq : ℕ → Prefix := Nat.rec (∅, 0) f
  let x := {t | t ∈ (seq (t+1)).1}
  have hx := limit_cylinder seq (fun n => hf n (seq n)) (fun n => hlt n (seq n))
  exact ⟨x, fun i => hw i (seq i) x (hx (i+1))⟩

theorem no_inter_union_cylinders {U : Ultrafilter ℕ} (hf : Free U)
    (s : ℕ → ℕ → Set ℕ) (k : ℕ → ℕ → ℕ) :
    ¬ ∀ x : Set ℕ, x ∈ U ↔ ∀ i, ∃ j, x ∈ cylinder (s i j) (k i j) := by
  intro h
  have cover (i : ℕ) (t : Set ℕ) (m : ℕ) :
      ∃ j, pad t m ∈ cylinder (s i j) (k i j) := by
    have hpad : pad t m ∈ U :=
      mem_of_superset (hf.tail m) fun _ hge hlt => (not_lt_of_ge hge hlt).elim
    exact (h _).mp hpad i
  obtain ⟨x, hx⟩ := complementary_branches s k cover
  have h₁ : x ∈ U := (h x).mpr fun i => (hx i).1
  have h₂ : xᶜ ∈ U := (h _).mpr fun i => (hx i).2
  exact Ultrafilter.compl_mem_iff_notMem.mp h₂ h₁

end Idempotent_Ultrafilters.Cantor
