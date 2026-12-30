module

public import Idempotent_Ultrafilters.KleeneConverse

/-!
# Tukey reducibility to a selective ultrafilter

An ultrafilter is Tukey reducible to a selective ultrafilter `p` if and only if it is generated
from the principal ultrafilters by limits along `p`. So for free ultrafilters below a selective
one, Tukey reducibility and Kleene reducibility coincide.

A monotone cofinal map is continuous on a cone below a member of `p`, and the relation
`f Y ⊆ A` becomes analytic there. This is the argument of N. Dobrinen and S. Todorcevic, *Tukey
types of ultrafilters* (2011), Theorem 20, for selective ultrafilters. The other direction
combines monotone cofinal maps along `p`, as in their Theorem 32 and Corollary 37.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

/-- There is a monotone cofinal map from `p` to `v`, both ordered by reverse inclusion. -/
def TukeyBelow (v p : UF) : Prop :=
  ∃ f : Set ℕ → Set ℕ, (∀ X ∈ p, f X ∈ v) ∧ (∀ X ∈ p, ∀ Y ∈ p, X ⊆ Y → f X ⊆ f Y) ∧
    ∀ A ∈ v, ∃ X ∈ p, f X ⊆ A

variable {p v : UF}

/-! ## From generated ultrafilters to cofinal maps -/

/-- The members of `X` with more than `n` predecessors in `X`. -/
def later (X : Set ℕ) (n : ℕ) : Set ℕ := {x ∈ X | n < ((Finset.range x).filter (· ∈ X)).card}

theorem later_mono {X Y : Set ℕ} (h : X ⊆ Y) (n : ℕ) : later X n ⊆ later Y n := fun _ hx =>
  ⟨h hx.1, hx.2.trans_le (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hi => h hi))⟩

theorem later_mem (hp : Free p) {X : Set ℕ} (hX : X ∈ p) (n : ℕ) : later X n ∈ p := by
  have ex : ∃ N, n < ((Finset.range N).filter (· ∈ X)).card := by
    induction n with
    | zero =>
      obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem hX
      exact ⟨x + 1, Finset.card_pos.2 ⟨x, by simpa using hx⟩⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨x, hx, hNx⟩ := Ultrafilter.nonempty_of_mem (inter_mem hX (hp.tail N))
      refine ⟨x + 1, Nat.succ_lt_succ_iff.2 hN |>.trans_le ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hx,
        Finset.card_insert_of_notMem (by simp)]
      exact Nat.succ_le_succ (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hNx)))
  obtain ⟨N, hN⟩ := ex
  refine mem_of_superset (inter_mem hX (hp.tail N)) fun x hx => ⟨hx.1, hN.trans_le ?_⟩
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hx.2))

theorem Generated.tukeyBelow (hp : IsSelective p) (h : Generated p v) : TukeyBelow v p := by
  induction h with
  | point n =>
    exact ⟨fun _ => {n}, fun _ _ => rfl, fun _ _ _ _ _ => Subset.rfl,
      fun A hA => ⟨univ, univ_mem, singleton_subset_iff.2 hA⟩⟩
  | @limit r w e _ ih =>
    choose f hf mono cof using ih
    refine ⟨fun X => {m | ∃ n ∈ X, m ∈ f n (later X n)}, fun X hX => ?_, fun X hX Y hY hXY => ?_,
      fun A hA => ?_⟩
    · exact (e _).2 (mem_of_superset hX fun n hn =>
        mem_of_superset (hf n _ (later_mem hp.1 hX n)) fun m hm => ⟨n, hn, hm⟩)
    · rintro m ⟨n, hn, hm⟩
      exact ⟨n, hXY hn, mono n _ (later_mem hp.1 hX n) _ (later_mem hp.1 hY n)
        (later_mono hXY n) hm⟩
    have ex (n : ℕ) : ∃ Y ∈ p, A ∈ w n → f n Y ⊆ A := by
      by_cases hn : A ∈ w n
      · obtain ⟨Y, hY, h⟩ := cof n A hn; exact ⟨Y, hY, fun _ => h⟩
      · exact ⟨univ, univ_mem, fun h => (hn h).elim⟩
    choose Y hY hYA using ex
    obtain ⟨H, hH, diag⟩ := hp.diagonal (fun i => ⋂ n ∈ Finset.range (i + 1), Y n)
      fun i => (biInter_finset_mem _).2 fun n _ => hY n
    refine ⟨H ∩ {n | A ∈ w n}, inter_mem hH ((e A).1 hA), ?_⟩
    rintro m ⟨n, ⟨hn, hnA⟩, hm⟩
    refine hYA n hnA (mono n _ (later_mem hp.1 (inter_mem hH ((e A).1 hA)) n) _ (hY n) ?_ hm)
    rintro x ⟨⟨hx, -⟩, hc⟩
    -- One of the predecessors of `x` is at least `n`.
    obtain ⟨i, hi, hni⟩ : ∃ i ∈ (Finset.range x).filter (· ∈ H ∩ {n | A ∈ w n}), n ≤ i := by
      by_contra! hlt
      refine absurd (Finset.card_le_card (t := Finset.range n) fun i hi => ?_)
        (by simpa using hc)
      exact Finset.mem_range.2 (hlt i hi)
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have := diag i hi.2.1 x hx hi.1
    exact mem_iInter₂.1 this n (Finset.mem_range.2 (Nat.lt_succ_of_le hni))

/-! ## From cofinal maps to generated ultrafilters -/

/-- The members of `X` up to `m`. -/
noncomputable def cut (X : Set ℕ) (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter (· ∈ X)

/-- A monotone map on a selective ultrafilter is decided by finite initial segments, below some
member of the ultrafilter. -/
theorem exists_decided (hp : IsSelective p) {f : Set ℕ → Set ℕ}
    (mono : ∀ X ∈ p, ∀ Y ∈ p, X ⊆ Y → f X ⊆ f Y) :
    ∃ H ∈ p, ∃ B : Finset ℕ → ℕ → Prop, ∀ X ∈ p, X ⊆ H → ∀ k,
      k ∉ f X ↔ ∃ m ∈ X, k ≤ m ∧ B (cut X m) k := by
  let B : Finset ℕ → ℕ → Prop := fun s k => ∃ X ∈ p, k ∉ f (↑s ∪ X)
  have ex (s : Finset ℕ) (k : ℕ) : ∃ W ∈ p, B s k → k ∉ f (↑s ∪ W) := by
    by_cases h : B s k
    · obtain ⟨W, hW, hk⟩ := h; exact ⟨W, hW, fun _ => hk⟩
    · exact ⟨univ, univ_mem, fun k => (h k).elim⟩
  choose W hW hB using ex
  obtain ⟨H, hH, diag⟩ := hp.diagonal
    (fun i => ⋂ s ∈ (Finset.range (i + 1)).powerset, ⋂ k ∈ Finset.range (i + 1), W s k)
    fun i => (biInter_finset_mem _).2 fun s _ => (biInter_finset_mem _).2 fun k _ => hW s k
  refine ⟨H, hH, B, fun X hX hXH k => ⟨fun hk => ?_, ?_⟩⟩
  · obtain ⟨m, hm, hkm⟩ := Ultrafilter.nonempty_of_mem (inter_mem hX (hp.1.tail k))
    refine ⟨m, hm, hkm, X, hX, ?_⟩
    rwa [union_eq_self_of_subset_left]
    exact fun n hn => (Finset.mem_filter.1 hn).2
  · rintro ⟨m, hm, hkm, hb⟩ hk
    have sub : X ⊆ ↑(cut X m) ∪ W (cut X m) k := fun j hj => by
      by_cases hjm : j ≤ m
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hjm), hj⟩)
      · have := diag m (hXH hm) j (hXH hj) (Nat.lt_of_not_le hjm)
        exact Or.inr (mem_iInter₂.1 (mem_iInter₂.1 this (cut X m)
          (Finset.mem_powerset.2 (Finset.filter_subset _ _))) k
            (Finset.mem_range.2 (Nat.lt_succ_of_le hkm)))
    exact hB _ _ hb (mono X hX _ (mem_of_superset hX sub) sub hk)

/-- The relation that results from `exists_decided` is analytic. -/
theorem analytic_decided (H : Set ℕ) (B : Finset ℕ → ℕ → Prop) :
    Analytic fun a y => supp y ⊆ H ∧
      ∀ k, k ∉ supp a → ∃ m ∈ supp y, k ≤ m ∧ B (cut (supp y) m) k := by
  obtain ⟨dec, hdec⟩ := exists_surjective_nat (Finset ℕ)
  let R (k n : ℕ) (q : Bool × Bool × ℕ × ℕ) : Prop := q.1 = true ∨
    (k ≤ q.2.2.1 ∧ (n = q.2.2.1 → q.2.1 = true) ∧ dec q.2.2.2 ⊆ Finset.range (q.2.2.1 + 1) ∧
      (n ≤ q.2.2.1 → (q.2.1 = true ↔ n ∈ dec q.2.2.2)) ∧ B (dec q.2.2.2) k)
  let π (k n : ℕ) (t : Bits × Bits × Witness) : Bool × Bool × ℕ × ℕ :=
    (t.1 k, t.2.1 n, t.2.2 (2 * k), t.2.2 (2 * k + 1))
  have hπ (k n : ℕ) : Continuous (π k n) :=
    ((continuous_apply k).comp continuous_fst).prodMk
      (((continuous_apply n).comp (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_apply (2 * k)).comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_apply (2 * k + 1)).comp (continuous_snd.comp continuous_snd))))
  refine ⟨(⋂ n, {t | t.2.1 n = true → n ∈ H}) ∩ ⋂ k, ⋂ n, π k n ⁻¹' {q | R k n q}, ?_, ?_⟩
  · refine IsClosed.inter (isClosed_iInter fun n => ?_)
      (isClosed_iInter fun k => isClosed_iInter fun n => (isClosed_discrete _).preimage (hπ k n))
    have hc : Continuous fun t : Bits × Bits × Witness => t.2.1 n :=
      (continuous_apply n).comp (continuous_fst.comp continuous_snd)
    exact (isClosed_discrete {b : Bool | b = true → n ∈ H}).preimage hc
  intro a y
  constructor
  · rintro ⟨hy, h⟩
    have ex (k : ℕ) : ∃ m e, a k = true ∨
        (k ≤ m ∧ y m = true ∧ dec e = cut (supp y) m ∧ B (dec e) k) := by
      by_cases hk : a k = true
      · exact ⟨0, 0, Or.inl hk⟩
      · obtain ⟨m, hm, hkm, hb⟩ := h k hk
        obtain ⟨e, he⟩ := hdec (cut (supp y) m)
        exact ⟨m, e, Or.inr ⟨hkm, hm, he, he ▸ hb⟩⟩
    choose m e hme using ex
    have even (k : ℕ) : 2 * k / 2 = k := by omega
    have odd (k : ℕ) : (2 * k + 1) / 2 = k := by omega
    refine ⟨fun i => if i % 2 = 0 then m (i / 2) else e (i / 2),
      mem_iInter.2 fun n hn => hy hn, mem_iInter.2 fun k => mem_iInter.2 fun n => ?_⟩
    change R k n _
    simp only [π, R, Nat.mul_mod_right, even, odd, ite_true]
    rw [show (2 * k + 1) % 2 = 1 by omega]
    simp only [one_ne_zero, ite_false]
    rcases hme k with hk | ⟨hkm, hm, he, hb⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hkm, fun h => h ▸ hm, he ▸ Finset.filter_subset _ _, fun hn => ?_, hb⟩
      rw [he, cut, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨Nat.lt_succ_of_le hn, h⟩, fun h => h.2⟩
  · rintro ⟨z, h1, h2⟩
    refine ⟨fun n hn => mem_iInter.1 h1 n hn, fun k hk => ?_⟩
    have h (n : ℕ) : R k n (π k n (a, y, z)) := mem_iInter.1 (mem_iInter.1 h2 k) n
    have h (n : ℕ) := (h n).resolve_left hk
    refine ⟨z (2 * k), (h _).2.1 rfl, (h 0).1, ?_⟩
    suffices cut (supp y) (z (2 * k)) = dec (z (2 * k + 1)) from this ▸ (h 0).2.2.2.2
    ext n
    rw [cut, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hn => ((h n).2.2.2.1 (Nat.le_of_lt_succ hn.1)).1 hn.2, fun hn =>
      have hl := Finset.mem_range.1 ((h n).2.2.1 hn)
      ⟨hl, ((h n).2.2.2.1 (Nat.le_of_lt_succ hl)).2 hn⟩⟩

theorem TukeyBelow.generated (hp : IsSelective p) (h : TukeyBelow v p) : Generated p v := by
  by_cases hv : Free v
  swap
  · obtain ⟨n, rfl⟩ := point_of_not_free hv
    exact .point n
  obtain ⟨f, hf, mono, cof⟩ := h
  obtain ⟨H, hH, B, hB⟩ := exists_decided hp mono
  refine (analytic_limit hp (analytic_decided H B) (fun a => ?_) hv).1
  constructor
  · intro ha
    obtain ⟨X, hX, hXa⟩ := cof _ ha
    have hs : supp (fun n => decide (n ∈ X ∩ H)) = X ∩ H := by ext n; simp [supp]
    refine ⟨fun n => decide (n ∈ X ∩ H), by rw [hs]; exact inter_mem hX hH, ?_⟩
    rw [hs]
    refine ⟨inter_subset_right, fun k hk => (hB _ (inter_mem hX hH) inter_subset_right k).1 ?_⟩
    exact fun h => hk (hXa (mono _ (inter_mem hX hH) _ hX inter_subset_left h))
  · rintro ⟨y, hy, hyH, h⟩
    refine mem_of_superset (hf _ hy) fun k hk => ?_
    by_contra hka
    exact (hB _ hy hyH k).2 (h k hka) hk

/-- An ultrafilter is Tukey reducible to a selective ultrafilter `p` if and only if it is
generated from the principal ultrafilters by limits along `p`. -/
theorem tukeyBelow_iff (hp : IsSelective p) : TukeyBelow v p ↔ Generated p v :=
  ⟨TukeyBelow.generated hp, Generated.tukeyBelow hp⟩

end Idempotent_Ultrafilters.Selective

namespace Idempotent_Ultrafilters.Kleene

open Selective

/-- Let `D` list all programs. A free ultrafilter is Kleene reducible to a selective ultrafilter
`u` if and only if it is Tukey reducible to `u`. -/
theorem reducible_iff_tukeyBelow {D : ℕ → Code} (hD : Function.Surjective D)
    {u v : Ultrafilter ℕ} (hu : IsSelective u) (hv : Free v) :
    Reducible D v u ↔ TukeyBelow v u :=
  (reducible_iff_generated hD hu hv).trans (tukeyBelow_iff hu).symm

end Idempotent_Ultrafilters.Kleene
