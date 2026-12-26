module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Infinite reservoirs ordered by almost inclusion

A smaller condition is stronger. The actual quotient is a separative
partial order, and descending sequences have lower bounds already before
taking the quotient. Countably many dense requirements can be met below
any prescribed condition by one cone of free ultrafilters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

structure Cond where
  val : Set ℕ
  infinite : val.Infinite

instance : Preorder Cond where
  le p q := (p.val \ q.val).Finite
  le_refl p := by simp
  le_trans p q r hp hq := by
    apply (hp.union hq).subset
    rintro n ⟨hn, he⟩
    by_cases h : n ∈ q.val
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl ⟨hn, h⟩

variable {p q r : Cond}

theorem Cond.finite (h : p ≤ q) : (p.val \ q.val).Finite := h

theorem Cond.of_subset (h : p.val ⊆ q.val) : p ≤ q := by
  change (p.val \ q.val).Finite
  rw [sdiff_eq_empty.mpr h]
  exact finite_empty

def Compatible (p q : Cond) : Prop := ∃ r, r ≤ p ∧ r ≤ q

theorem compatible_iff : Compatible p q ↔ (p.val ∩ q.val).Infinite := by
  constructor
  · rintro ⟨r, hp, hq⟩
    apply (r.infinite.sdiff ((Cond.finite hp).union (Cond.finite hq))).mono
    rintro i ⟨hi, he⟩
    exact ⟨by_contra fun h => he (Or.inl ⟨hi, h⟩), by_contra fun h => he (Or.inr ⟨hi, h⟩)⟩
  · exact fun h => ⟨⟨_, h⟩, Cond.of_subset inter_subset_left, Cond.of_subset inter_subset_right⟩

theorem separate (h : ¬ p ≤ q) : ∃ r ≤ p, ¬ Compatible r q := by
  let r : Cond := ⟨p.val \ q.val, h⟩
  refine ⟨r, Cond.of_subset sdiff_subset, ?_⟩
  rw [compatible_iff]
  intro hi
  exact hi (finite_empty.subset fun _ hx => (hx.1.2 hx.2).elim)

/-- Equality of conditions in this partial order means equality modulo finite sets. -/
abbrev ModFin := Antisymmetrization Cond (· ≤ ·)

def quotient (p : Cond) : ModFin := toAntisymmetrization _ p

@[simp] theorem quotient_le : quotient p ≤ quotient q ↔ p ≤ q :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem quotient_eq : quotient p = quotient q ↔
    (p.val \ q.val).Finite ∧ (q.val \ p.val).Finite := toAntisymmetrization_eq _ _ _

theorem separative {a b : ModFin} (h : ¬ a ≤ b) :
    ∃ c ≤ a, ¬ ∃ d, d ≤ c ∧ d ≤ b := by
  induction a using Antisymmetrization.ind with
  | _ p =>
    induction b using Antisymmetrization.ind with
    | _ q =>
      obtain ⟨r, hr, hs⟩ := separate (p := p) (q := q) (fun e => h (quotient_le.mpr e))
      refine ⟨quotient r, quotient_le.mpr hr, ?_⟩
      rintro ⟨d, hd⟩
      induction d using Antisymmetrization.ind with
      | _ s => exact hs ⟨s, quotient_le.mp hd.1, quotient_le.mp hd.2⟩

/-- Choose one point from each finite intersection, above its stage number.
Almost inclusion is sufficient since there are only finitely many errors
at any given stage. -/
theorem closed (P : ℕ → Cond) (h : Antitone P) : ∃ r, ∀ n, r ≤ P n := by
  have pick (n : ℕ) : ∃ a : ℕ, n < a ∧ ∀ i ≤ n, a ∈ (P i).val := by
    have he : (⋃ i ∈ Iic n, (P n).val \ (P i).val).Finite :=
      (finite_Iic n).biUnion fun _ hi => Cond.finite (h hi)
    obtain ⟨a, ⟨ha, hn⟩, ht⟩ := ((P n).infinite.sdiff he).exists_gt n
    exact ⟨a, ht, fun i hi => by_contra fun e =>
      hn (mem_biUnion (show i ∈ Iic n from hi) ⟨ha, e⟩)⟩
  choose f hf hs using pick
  have hi : (range f).Infinite := by
    intro he
    obtain ⟨b, hb⟩ := he.bddAbove
    exact (hf b).not_ge (hb (mem_range_self b))
  refine ⟨⟨_, hi⟩, fun i => ?_⟩
  change (range f \ (P i).val).Finite
  apply ((finite_Iio i).image f).subset
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  exact ⟨n, lt_of_not_ge (fun h => hn (hs n i h)), rfl⟩

theorem closed_quotient (P : ℕ → ModFin) (h : Antitone P) : ∃ r, ∀ n, r ≤ P n := by
  let A (i : ℕ) : Cond := ofAntisymmetrization _ (P i)
  have e (i : ℕ) : quotient (A i) = P i := toAntisymmetrization_ofAntisymmetrization ..
  have ha : Antitone A := fun _ _ hij => quotient_le.mp (by rw [e, e]; exact h hij)
  obtain ⟨r, hr⟩ := closed A ha
  exact ⟨quotient r, fun n => (quotient_le.mpr (hr n)).trans_eq (e n)⟩

theorem free_below (p : Cond) : ∃ u : Ultrafilter ℕ, Free u ∧ p.val ∈ u := by
  let f : ℕ → ℕ := fun n => (p.infinite.natEmbedding _ n).val
  have hin : Function.Injective f := fun _ _ h =>
    (p.infinite.natEmbedding _).injective (Subtype.ext h)
  refine ⟨(hyperfilter ℕ).map f, ?_, ?_⟩
  · intro i hi
    have hf : (f ⁻¹' {i}).Finite := (finite_singleton i).preimage hin.injOn
    exact hf.notMem_hyperfilter hi
  · rw [Ultrafilter.mem_map]
    exact univ_mem' fun n => (p.infinite.natEmbedding _ n).property

variable {u : Ultrafilter ℕ}

theorem infinite_mem (h : Free u) {A : Set ℕ} (ha : A ∈ u) : A.Infinite := by
  intro hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨n, hn, hl⟩ := Ultrafilter.nonempty_of_mem (inter_mem ha (h.tail (b+1)))
  exact (show b < n from hl).not_ge (hb hn)

theorem upward (h : Free u) (hp : p.val ∈ u) (he : p ≤ q) : q.val ∈ u := by
  by_contra hn
  exact (infinite_mem h (inter_mem hp (Ultrafilter.compl_mem_iff_notMem.mpr hn)))
    (Cond.finite he)

theorem compatible_mem (h : Free u) (hp : p.val ∈ u) (hq : q.val ∈ u) :
    Compatible p q := compatible_iff.mpr (infinite_mem h (inter_mem hp hq))

def Dense (D : Set Cond) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

def Meets (u : Ultrafilter ℕ) (D : Set Cond) : Prop := ∃ p ∈ D, p.val ∈ u

def Generic (𝒟 : Set (Set Cond)) (u : Ultrafilter ℕ) : Prop :=
  Free u ∧ ∀ D ∈ 𝒟, Meets u D

theorem dense_sequence (P : ℕ → Set Cond) (h : ∀ n, Dense (P n)) (p : Cond) :
    ∃ r ≤ p, ∀ n, ∃ q ∈ P n, r ≤ q := by
  choose step hs he using fun n q => h n q
  let run := Nat.rec (motive := fun _ => Cond) p step
  have hm : Antitone run := antitone_nat_of_succ_le fun _ => he _ _
  obtain ⟨r, hr⟩ := closed run hm
  exact ⟨r, hr 0, fun n => ⟨run (n+1), hs n (run n), hr (n+1)⟩⟩

theorem dense_countable {ι : Type} [Countable ι] (P : ι → Set Cond)
    (h : ∀ i, Dense (P i)) (p : Cond) : ∃ r ≤ p, ∀ i, ∃ q ∈ P i, r ≤ q := by
  obtain ⟨g, hg⟩ := ((countable_range P).insert univ).exists_eq_range (insert_nonempty _ _)
  have hd (n) : Dense (g n) := by
    have hm : g n ∈ insert univ (range P) := hg.symm ▸ mem_range_self n
    rcases hm with he | ⟨i, hi⟩
    · rw [he]
      exact fun p => ⟨p, trivial, le_rfl⟩
    · rw [← hi]
      exact h i
  obtain ⟨r, hr, hs⟩ := dense_sequence g hd p
  refine ⟨r, hr, fun i => ?_⟩
  have he : P i ∈ range g := by rw [← hg]; exact Or.inr (mem_range_self i)
  obtain ⟨n, hn⟩ := he
  rw [← hn]
  exact hs n

theorem generic_cone {𝒟 : Set (Set Cond)} (hc : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, Dense D) (p : Cond) :
    ∃ r ≤ p, ∀ u : Ultrafilter ℕ, Free u → r.val ∈ u → Generic 𝒟 u := by
  let _ : Countable 𝒟 := hc
  obtain ⟨r, hr, he⟩ := dense_countable (fun i : 𝒟 => i.val) (fun i => hd _ i.property) p
  refine ⟨r, hr, fun u hu hru => ⟨hu, ?_⟩⟩
  intro D hm
  obtain ⟨q, hq, hle⟩ := he ⟨D, hm⟩
  exact ⟨q, hq, upward hu hru hle⟩

theorem exists_generic {𝒟 : Set (Set Cond)} (hc : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, Dense D) (p : Cond) :
    ∃ u : Ultrafilter ℕ, Generic 𝒟 u ∧ p.val ∈ u := by
  obtain ⟨r, hr, he⟩ := generic_cone hc hd p
  obtain ⟨u, hu, hm⟩ := free_below r
  exact ⟨u, he u hu hm, upward hu hm hr⟩

end Idempotent_Ultrafilters.Forcing
