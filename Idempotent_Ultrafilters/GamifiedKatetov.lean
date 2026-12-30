module

public import Idempotent_Ultrafilters.Generated

/-!
# The gamified Katětov order on ultrafilters

T. Kihara and M. Ng, *The game-theoretic Katětov order and idealised effective subtoposes*
(arXiv:2602.08138v2, Definition 3.9), use partial continuous maps, not necessarily computable
ones. An ultrafilter `v` lies below `p` in this order if and only if it is generated from the
principal ultrafilters by limits along `p`. See also their Theorem 3.23 on Fubini powers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

/-- The first `n` terms of `x`. -/
def pre (x : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map x

/-- A tree of finite sequences in which the successors of every vertex form a set in `p`
(Definition 3.8 there). -/
structure Branching (p : UF) (T : Set (List ℕ)) : Prop where
  root : [] ∈ T
  init : ∀ s n, s ++ [n] ∈ T → s ∈ T
  large : ∀ s ∈ T, {n | s ++ [n] ∈ T} ∈ p

/-- Definition 3.9 there. The partial function `φ` on finite sequences is coherent and
represents a partial continuous function `Φ`, which is defined at `x` with value `m` if
`φ (pre x n) = some m` for some `n`. For every `A ∈ v` there is a `p`-branching tree such that
`Φ` is defined on all its infinite branches and takes values in `A` there. -/
def GamifiedKatetov (v p : UF) : Prop :=
  ∃ φ : List ℕ → Option ℕ, (∀ s t a b, φ s = some a → φ (s ++ t) = some b → a = b) ∧
    ∀ A ∈ v, ∃ T, Branching p T ∧
      ∀ x : ℕ → ℕ, (∀ n, pre x n ∈ T) → ∃ n, ∃ m ∈ A, φ (pre x n) = some m

variable {p v : UF}

private theorem pre_succ (x : ℕ → ℕ) (n : ℕ) : pre x (n + 1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

private theorem pre_cons (x : ℕ → ℕ) (n : ℕ) :
    pre x (n + 1) = x 0 :: pre (fun i => x (i + 1)) n := by
  simp [pre, List.range_succ_eq_map, Function.comp_def]

private theorem Branching.inter {S T : Set (List ℕ)} (hs : Branching p S) (ht : Branching p T) :
    Branching p (S ∩ T) :=
  ⟨⟨hs.root, ht.root⟩, fun s n h => ⟨hs.init s n h.1, ht.init s n h.2⟩,
    fun s h => inter_mem (hs.large s h.1) (ht.large s h.2)⟩

private theorem Branching.branch {T : Set (List ℕ)} (h : Branching p T) :
    ∃ x : ℕ → ℕ, ∀ n, pre x n ∈ T := by
  have next (s : List ℕ) : ∃ n, s ∈ T → s ++ [n] ∈ T := by
    by_cases hs : s ∈ T
    · obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem (h.large s hs)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun k => (hs k).elim⟩
  choose g hg using next
  let S : ℕ → List ℕ := fun n => Nat.rec [] (fun _ s => s ++ [g s]) n
  have hS (n : ℕ) : S n ∈ T := by
    induction n with
    | zero => exact h.root
    | succ n ih => exact hg _ ih
  refine ⟨fun n => g (S n), fun n => ?_⟩
  suffices pre (fun n => g (S n)) n = S n from this ▸ hS n
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, ih]

private theorem of_generated (h : Generated p v) : GamifiedKatetov v p := by
  induction h with
  | point m =>
    refine ⟨fun _ => some m, fun _ _ a b ha hb => ?_, fun A hA => ⟨univ, ?_, fun x _ => ?_⟩⟩
    · exact Option.some.inj (ha.symm.trans hb)
    · exact ⟨trivial, fun _ _ _ => trivial, fun _ _ => univ_mem⟩
    · exact ⟨0, m, hA, rfl⟩
  | @limit r f e _ ih =>
    choose φ coh hφ using ih
    refine ⟨fun | [] => none | n :: s => φ n s, ?_, fun A hA => ?_⟩
    · intro s t a b ha hb
      cases s with
      | nil => cases ha
      | cons n s => exact coh n s t a b ha hb
    have trees (n : ℕ) : ∃ T, A ∈ f n → Branching p T ∧ ∀ x : ℕ → ℕ, (∀ k, pre x k ∈ T) →
        ∃ k, ∃ m ∈ A, φ n (pre x k) = some m := by
      by_cases hn : A ∈ f n
      · obtain ⟨T, hT⟩ := hφ n A hn
        exact ⟨T, fun _ => hT⟩
      · exact ⟨∅, fun k => (hn k).elim⟩
    choose T hT using trees
    refine ⟨{l | match l with | [] => True | n :: s => A ∈ f n ∧ s ∈ T n}, ?_, fun x hx => ?_⟩
    · refine ⟨trivial, fun s n h => ?_, fun s h => ?_⟩
      · cases s with
        | nil => trivial
        | cons k s => exact ⟨h.1, (hT k h.1).1.init s n h.2⟩
      · cases s with
        | nil => exact mem_of_superset ((e A).1 hA) fun n hn => ⟨hn, (hT n hn).1.root⟩
        | cons k s =>
          exact mem_of_superset ((hT k h.1).1.large s h.2) fun n hn => ⟨h.1, hn⟩
    · have hx' (n : ℕ) : A ∈ f (x 0) ∧ pre (fun i => x (i + 1)) n ∈ T (x 0) := by
        have := hx (n + 1)
        rw [pre_cons] at this
        exact this
      obtain ⟨n, m, hm, hn⟩ := (hT _ (hx' 0).1).2 _ fun n => (hx' n).2
      exact ⟨n + 1, m, hm, by rw [pre_cons]; exact hn⟩

private theorem generated_of (h : GamifiedKatetov v p) : Generated p v := by
  obtain ⟨φ, coh, hφ⟩ := h
  -- The value `m` is reached at `s` or before.
  let Hit (s : List ℕ) (m : ℕ) : Prop := ∃ t, t <+: s ∧ φ t = some m
  have unique {s s' : List ℕ} {a b : ℕ} (ha : Hit s a) (hb : Hit (s ++ s') b) : a = b := by
    obtain ⟨t, ht, h⟩ := ha
    obtain ⟨t', ht', h'⟩ := hb
    rcases List.prefix_or_prefix_of_prefix (ht.trans (List.prefix_append s s')) ht' with k | k
    · obtain ⟨w, rfl⟩ := k; exact coh _ _ _ _ h h'
    · obtain ⟨w, rfl⟩ := k; exact (coh _ _ _ _ h' h).symm
  -- From the position `s` one can force values in `A`.
  let Win (A : Set ℕ) (s : List ℕ) : Prop := ∃ T, Branching p T ∧
    ∀ x : ℕ → ℕ, (∀ n, pre x n ∈ T) → ∃ n, ∃ m ∈ A, Hit (s ++ pre x n) m
  let Good (s : List ℕ) : Prop := ∃ w, Generated p w ∧ ∀ A, Win A s → A ∈ w
  have good_hit {s : List ℕ} {m : ℕ} (hs : Hit s m) : Good s := by
    refine ⟨pure m, .point m, fun A ⟨T, hT, hA⟩ => ?_⟩
    obtain ⟨x, hx⟩ := hT.branch
    obtain ⟨n, k, hk, h⟩ := hA x hx
    rw [← unique hs h] at hk
    exact hk
  have good_step {s : List ℕ} (hs : {n | Good (s ++ [n])} ∈ p) : Good s := by
    have ex (n : ℕ) : ∃ w, Generated p w ∧ (Good (s ++ [n]) → ∀ A, Win A (s ++ [n]) → A ∈ w) := by
      by_cases hn : Good (s ++ [n])
      · obtain ⟨w, hw, k⟩ := hn; exact ⟨w, hw, fun _ => k⟩
      · exact ⟨pure 0, .point 0, fun k => (hn k).elim⟩
    choose w hw k using ex
    refine ⟨p.bind w, .limit (f := w) (fun A => Iff.rfl) hw, fun A ⟨T, hT, hA⟩ => ?_⟩
    change {n | A ∈ w n} ∈ p
    have hr : {n | [n] ∈ T} ∈ p := hT.large [] hT.root
    refine mem_of_superset (inter_mem hs hr) fun n hn => k n hn.1 A ?_
    refine ⟨{t | n :: t ∈ T}, ⟨hn.2, fun t i ht => hT.init (n :: t) i ht,
      fun t ht => hT.large (n :: t) ht⟩, fun x hx => ?_⟩
    let y : ℕ → ℕ := fun | 0 => n | i + 1 => x i
    have hy (i : ℕ) : pre y (i + 1) = n :: pre x i := pre_cons y i
    obtain ⟨i, m, hm, h⟩ := hA y fun i => by
      cases i with
      | zero => exact hT.root
      | succ i => rw [hy]; exact hx i
    cases i with
    | zero =>
      obtain ⟨t, ht, h⟩ := h
      refine ⟨0, m, hm, t, ht.trans ?_, h⟩
      simp [pre]
    | succ i =>
      refine ⟨i, m, hm, ?_⟩
      rw [hy] at h
      simpa using h
  have good : Good [] := by
    by_contra bad
    let B : Set (List ℕ) := {s | ∀ t, t <+: s → ¬ Good t}
    have hB : Branching p B := by
      refine ⟨fun t ht => ?_, fun s n h t ht => h t (ht.trans (List.prefix_append _ _)),
        fun s hs => ?_⟩
      · rw [List.prefix_nil.1 ht]; exact bad
      · have : {n | Good (s ++ [n])}ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 fun h =>
          hs s (List.prefix_refl s) (good_step h)
        refine mem_of_superset this fun n hn t ht => ?_
        rcases List.prefix_concat_iff.1 ht with rfl | ht
        · exact hn
        · exact hs t ht
    obtain ⟨T, hT, h⟩ := hφ univ univ_mem
    obtain ⟨x, hx⟩ := (hB.inter hT).branch
    obtain ⟨n, m, -, hn⟩ := h x fun n => (hx n).2
    exact (hx n).1 _ (List.prefix_refl _) (good_hit ⟨_, List.prefix_refl _, hn⟩)
  obtain ⟨w, hw, k⟩ := good
  have : (w : Filter ℕ) ≤ v := fun A hA => by
    obtain ⟨T, hT, h⟩ := hφ A hA
    refine k A ⟨T, hT, fun x hx => ?_⟩
    obtain ⟨n, m, hm, hn⟩ := h x hx
    exact ⟨n, m, hm, _, List.prefix_refl _, hn⟩
  rwa [← Ultrafilter.coe_le_coe.1 this]

/-- For ultrafilters `v` and `p` on `ω`, `v` is below `p` in the gamified Katětov order if and
only if `v` is generated from the principal ultrafilters by limits along `p`. -/
theorem gamifiedKatetov_iff : GamifiedKatetov v p ↔ Generated p v :=
  ⟨generated_of, of_generated⟩

end Idempotent_Ultrafilters.Selective
