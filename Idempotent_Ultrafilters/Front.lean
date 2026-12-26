module

public import Idempotent_Ultrafilters.Selective
public import Mathlib.Data.Finset.Max

/-!
# Fronts on large sets

We use a slightly weaker hitting assumption than the usual front condition:
only members of the ultrafilter need to contain a front member. Selectivity
then gives induction from the front back to the empty set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

variable {p : Ultrafilter ℕ} {I : Type}

theorem IsSelective.finset_diagonal (hp : IsSelective p)
    (P : Finset ℕ → Set ℕ) (hP : ∀ s, P s ∈ p) :
    ∃ H ∈ p, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ H → ∀ j ∈ H, (∀ i ∈ s, i < j) → j ∈ P s := by
  let Q (i : ℕ) := {j | ∀ s ∈ (Finset.range (i+1)).powerset, j ∈ P s}
  have hQ (i) : Q i ∈ p :=
    (eventually_all_finset _).mpr fun s _ => hP s
  obtain ⟨H, hH, hh⟩ := hp.diagonal Q hQ
  refine ⟨H ∩ P ∅, inter_mem hH (hP _), ?_⟩
  intro s hs j hj hlt
  obtain rfl | hne := s.eq_empty_or_nonempty
  · exact hj.2
  have hm := s.max'_mem hne
  apply hh _ (hs hm).1 j hj.1 (hlt _ hm) s
  exact Finset.mem_powerset.mpr fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))

/-- If some finite subset of every large set is a stopping point, a
property propagated through large sets of children holds at the root. -/
theorem IsSelective.barrier_induction (hp : IsSelective p)
    (F : Set (Finset ℕ)) (hit : ∀ H ∈ p, ∃ s ∈ F, (s : Set ℕ) ⊆ H)
    (G : Finset ℕ → Prop) (base : ∀ s ∈ F, G s)
    (step : ∀ s ∉ F, {n | G (insert n s)} ∈ p → G s) : G ∅ := by
  by_contra bad
  let P (s : Finset ℕ) := {n | ¬ G s → ¬ G (insert n s)}
  have hP (s) : P s ∈ p := by
    by_cases h : G s
    · exact univ_mem' fun _ hn => (hn h).elim
    have hn : {n | G (insert n s)} ∉ p := fun hg =>
      h (step s (fun hs => h (base s hs)) hg)
    exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hn) fun _ hm _ => hm
  obtain ⟨H, hH, hh⟩ := hp.finset_diagonal P hP
  have allbad (s : Finset ℕ) : (s : Set ℕ) ⊆ H → ¬ G s := by
    induction s using Finset.eraseInduction with
    | H s ih =>
      intro hs
      obtain rfl | hne := s.eq_empty_or_nonempty
      · exact bad
      let k := s.max' hne
      have hk : k ∈ s := s.max'_mem hne
      have ha : (↑(s.erase k) : Set ℕ) ⊆ H := fun _ h => hs (Finset.mem_of_mem_erase h)
      have hm := hh _ ha k (hs hk) (fun i hi => s.lt_max'_of_mem_erase_max' hne hi)
        (ih k hk ha)
      rwa [Finset.insert_erase hk] at hm
  obtain ⟨s, hs, hsub⟩ := hit H hH
  exact allbad s hsub (base s hs)

/-- A front relative to the large subsets of a base. No member has a
proper end-extension in the front. -/
structure Front (p : Ultrafilter ℕ) (X : Set ℕ) (F : Set (Finset ℕ)) : Prop where
  large : X ∈ p
  inside : ∀ s ∈ F, (s : Set ℕ) ⊆ X
  terminal : ∀ s ∈ F, ∀ a : Finset ℕ, (∀ i ∈ s, ∀ j ∈ a, i < j) → s ∪ a ∈ F → a = ∅
  hit : ∀ H ∈ p, H ⊆ X → ∃ s ∈ F, (s : Set ℕ) ⊆ H

variable {F : Set (Finset ℕ)} {X : Set ℕ}

private def ReadsAt (p : Ultrafilter ℕ) (F : Set (Finset ℕ))
    (f : Finset ℕ → (I → Bool) → Bool) (s : Finset ℕ) (t : Tree I) : Prop :=
  ((∀ a ∈ F, Monotone (f a)) → t.Mono) ∧
  ∀ x, ∃ H ∈ p, ∀ a : Finset ℕ, (a : Set ℕ) ⊆ H → s ∪ a ∈ F →
    (t.eval p x ↔ f (s ∪ a) x = true)

private theorem reads_node (hp : IsSelective p) {f : Finset ℕ → (I → Bool) → Bool}
    {s : Finset ℕ} (hs : s ∉ F) (h : {n | ∃ t, ReadsAt p F f (insert n s) t} ∈ p) :
    ∃ t, ReadsAt p F f s t := by
  let Good (n : ℕ) := ∃ t, ReadsAt p F f (insert n s) t
  let T (n : ℕ) : Tree I := if hn : Good n then Classical.choose hn
    else .leaf (fun _ => false) continuous_const
  have hT (n : ℕ) (hn : Good n) : ReadsAt p F f (insert n s) (T n) := by
    simp only [T, dite_eq_left hn]
    exact Classical.choose_spec hn
  refine ⟨.node T, ?_, ?_⟩
  · intro hm n
    by_cases hn : Good n
    · exact (hT n hn).1 hm
    · simp only [T, dite_eq_right hn, Tree.Mono]
      exact monotone_const
  intro x
  have aux (n : ℕ) : ∃ H ∈ p, Good n → ∀ a : Finset ℕ,
      (a : Set ℕ) ⊆ H → insert n s ∪ a ∈ F →
      ((T n).eval p x ↔ f (insert n s ∪ a) x = true) := by
    by_cases hn : Good n
    · obtain ⟨H, hH, h₁⟩ := (hT n hn).2 x
      exact ⟨H, hH, fun _ => h₁⟩
    · exact ⟨univ, univ_mem, fun h' => (hn h').elim⟩
  choose H hH htest using aux
  obtain ⟨A, hA, ha⟩ := hp.diagonal H hH
  let B := {n | (T n).eval p x}
  have he : {n | (Tree.node T).eval p x ↔ (T n).eval p x} ∈ p := by
    by_cases hb : B ∈ p
    · exact mem_of_superset hb fun _ hn => iff_of_true hb hn
    · exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hb)
        fun _ hn => iff_of_false hb hn
  refine ⟨_, inter_mem hA (inter_mem h he), ?_⟩
  intro a hsub hf
  have hne : a.Nonempty := by
    obtain rfl | hne := a.eq_empty_or_nonempty
    · exact (hs (by simpa using hf)).elim
    · exact hne
  let m := a.min' hne
  have hm : m ∈ a := a.min'_mem hne
  have heq : insert m s ∪ a.erase m = s ∪ a := by
    rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hm]
  have hl : (↑(a.erase m) : Set ℕ) ⊆ H m := fun i hi =>
    ha m (hsub hm).1 i (hsub (Finset.mem_of_mem_erase hi)).1
      (a.min'_lt_of_mem_erase_min' hne hi)
  have ht := htest m (hsub hm).2.1 _ hl (heq.symm ▸ hf)
  rw [heq] at ht
  exact (hsub hm).2.2.trans ht

/-- A continuous test at each front member gives a single well-founded
limit tree whose value is the homogeneous bit on some large subset. -/
theorem Front.tree (hF : Front p X F) (hp : IsSelective p)
    (f : Finset ℕ → (I → Bool) → Bool) (hc : ∀ a ∈ F, Continuous (f a)) :
    ∃ t : Tree I, ((∀ a ∈ F, Monotone (f a)) → t.Mono) ∧
      ∀ x e, (t.eval p x ↔ e = true) ↔
        ∃ H ∈ p, H ⊆ X ∧ ∀ a ∈ F, (a : Set ℕ) ⊆ H → f a x = e := by
  have hit (H : Set ℕ) (hH : H ∈ p) : ∃ s ∈ F, (s : Set ℕ) ⊆ H := by
    obtain ⟨s, hs, ha⟩ := hF.hit _ (inter_mem hH hF.large) inter_subset_right
    exact ⟨s, hs, ha.trans inter_subset_left⟩
  have base (s : Finset ℕ) (hs : s ∈ F) : ∃ t, ReadsAt p F f s t := by
    refine ⟨.leaf (f s) (hc s hs), fun hm => hm s hs, ?_⟩
    intro x
    have hg : ∀ᶠ j in p, ∀ i ∈ s, i < j := (eventually_all_finset s).mpr
      fun i _ => hp.1.tail (i+1)
    refine ⟨_, hg, ?_⟩
    intro a ha hf
    have h0 := hF.terminal s hs a (fun i hi j hj => ha hj i hi) hf
    rw [h0, Finset.union_empty]
    exact Iff.rfl
  obtain ⟨t, ht, ha⟩ := hp.barrier_induction F hit (fun s => ∃ t, ReadsAt p F f s t)
    base (fun _ hs h => reads_node hp hs h)
  refine ⟨t, ht, fun x e => ?_⟩
  obtain ⟨H, hH, hh⟩ := ha x
  simp only [Finset.empty_union] at hh
  constructor
  · intro h
    refine ⟨_, inter_mem hH hF.large, inter_subset_right, fun a hf hsub => ?_⟩
    exact Bool.eq_iff_iff.mpr ((hh a (hsub.trans inter_subset_left) hf).symm.trans h)
  · rintro ⟨K, hK, _, h'⟩
    obtain ⟨s, hs, hsub⟩ := hit _ (inter_mem hH hK)
    rw [← h' s hs (hsub.trans inter_subset_right)]
    exact hh s (hsub.trans inter_subset_left) hs

end Idempotent_Ultrafilters.Selective
