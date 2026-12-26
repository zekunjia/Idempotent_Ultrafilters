module

public import Idempotent_Ultrafilters.Words

/-!
# Simultaneous finite-union tests

A pair of words chosen at each stage have one common endpoint. A decreasing
sequence of masks records the tests inherited from every earlier stage. Keeping
both ordered sections at each step handles *every* choice of one word per
selected stage, including alternating choices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

/-- Read the first stage from the left sequence, then alternate sides. -/
def alternating (l r : ℕ → Word) : ℕ → List ℕ → Word
  | i, [] => l i
  | i, j :: js => glue (l i) (alternating r l j js)

/-- Union over a nonempty list of stages, using the word chosen at each stage. -/
def pack (f : ℕ → Word) : ℕ → List ℕ → Word := alternating f f

/-- A synchronized pair of sequences passing the triangular system of tests. -/
structure Arrangement (T : ℕ → Mask) (l r : ℕ → Word) : Prop where
  meet : ∀ i, lo (l i) = hi (r i)
  increasing : StrictMono (fun i => lo (l i))
  separated : ∀ {i j : ℕ} {s t : Word}, i < j →
    (s = l i ∨ s = r i) → (t = l j ∨ t = r j) → hi s < lo t
  tested : ∀ i, l i ∈ T i ∧ r i ∈ T i
  valid : ∀ (f g : ℕ → Word), (∀ i, f i = l i ∨ f i = r i) →
    (∀ i, g i = l i ∨ g i = r i) →
    ∀ (i : ℕ) (js : List ℕ), (i :: js).Pairwise (· < ·) →
    lo (alternating f g i js) = lo (f i) ∧
    hi (alternating f g i js) =
      hi ((if js.length % 2 = 1 then g else f) ((i :: js).getLast (by simp))) ∧
    ∀ j ≤ i, alternating f g i js ∈ T j

variable {T : ℕ → Mask} {l r : ℕ → Word}

theorem Arrangement.packet (h : Arrangement T l r) (f : ℕ → Word)
    (hf : ∀ i, f i = l i ∨ f i = r i)
    (i : ℕ) (js : List ℕ) (hs : (i :: js).Pairwise (· < ·)) :
    lo (pack f i js) = lo (f i) ∧
    hi (pack f i js) = hi (f ((i :: js).getLast (by simp))) ∧
    ∀ j ≤ i, pack f i js ∈ T j := by
  simpa only [pack, ite_self] using h.valid f f hf hf i js hs

variable {i j : ℕ} {js : List ℕ}

theorem Arrangement.alternating_mem (h : Arrangement T l r)
    (hs : (i :: js).Pairwise (· < ·)) (hj : j ≤ i) : alternating l r i js ∈ T j :=
  (h.valid l r (fun _ => .inl rfl) (fun _ => .inr rfl) i js hs).2.2 j hj

theorem Arrangement.alternating_lo (h : Arrangement T l r)
    (hs : (i :: js).Pairwise (· < ·)) : lo (alternating l r i js) = lo (l i) :=
  (h.valid l r (fun _ => .inl rfl) (fun _ => .inr rfl) i js hs).1

theorem Arrangement.alternating_hi (h : Arrangement T l r)
    (hs : (i :: js).Pairwise (· < ·)) (he : js.length % 2 = 1) :
    hi (alternating l r i js) = hi (r ((i :: js).getLast (by simp))) := by
  simpa only [ite_eq_left he] using
    (h.valid l r (fun _ => .inl rfl) (fun _ => .inr rfl) i js hs).2.1

private theorem from_sections (F : ℕ → Mask) (hm : ∀ i, lo (l i) = hi (r i))
    (ht : ∀ i, F i ⊆ T i) (hd : Antitone F)
    (hc : ∀ i, ∀ s, (s = l i ∨ s = r i) → s ∈ F i ∧ F (i+1) ⊆ sec (F i) s) :
    Arrangement T l r := by
  have separated {i j : ℕ} {s t : Word} (hij : i < j)
      (hs : s = l i ∨ s = r i) (ht' : t = l j ∨ t = r j) : hi s < lo t :=
    ((hc i s hs).2 (hd (Nat.succ_le_of_lt hij) (hc j t ht').1)).1
  refine ⟨hm, ?_, separated, ?_, ?_⟩
  · exact fun i j hij =>
      (lo_le_hi (l i)).trans_lt (separated hij (.inl rfl) (.inl rfl))
  · exact fun k => ⟨ht k (hc k _ (.inl rfl)).1, ht k (hc k _ (.inr rfl)).1⟩
  intro f g hf hg i js hs
  suffices lo (alternating f g i js) = lo (f i) ∧
      hi (alternating f g i js) =
        hi ((if js.length % 2 = 1 then g else f) ((i :: js).getLast (by simp))) ∧
      alternating f g i js ∈ F i from
    ⟨this.1, this.2.1, fun j hj => ht j (hd hj this.2.2)⟩
  induction js generalizing i f g with
  | nil => exact ⟨rfl, rfl, (hc i _ (hf i)).1⟩
  | cons k ks ih =>
    obtain ⟨hik, hks⟩ := List.pairwise_cons.mp hs
    have hlt := hik k (by simp)
    obtain ⟨_, hlast, hmem⟩ := ih g f hg hf k hks
    have hx := (hc i _ (hf i)).2 (hd (Nat.succ_le_of_lt hlt) hmem)
    rw [alternating, List.getLast_cons_cons, List.length_cons]
    refine ⟨lo_glue hx.1, (hi_glue hx.1).trans (hlast.trans ?_), hx.2⟩
    by_cases hk : ks.length % 2 = 1
    · rw [ite_eq_left hk, ite_eq_right (show ¬ (ks.length + 1) % 2 = 1 by omega)]
    · rw [ite_eq_right hk, ite_eq_left (show (ks.length + 1) % 2 = 1 by omega)]

/-- Recursive construction from the intersection and synchronized-section criteria.
The ordering built into the sections already supplies separation from all earlier
stages, so only the bound zero is needed in the choice hypothesis. -/
theorem array_rec {P : Mask → Prop}
    (hinter : ∀ F G, P F → P G → P (F ∩ G))
    (hstep : ∀ F, P F → ∀ n : ℕ, ∃ l r : Word, lo l = hi r ∧ lo l > n ∧ lo r > n ∧
      l ∈ F ∧ r ∈ F ∧ P (sec F l) ∧ P (sec F r))
    (ht : ∀ i, P (T i)) :
    ∃ l r : ℕ → Word, Arrangement T l r := by
  choose L R h using fun A : {F : Mask // P F} => hstep A.val A.property 0
  let next (i : ℕ) (A : {F : Mask // P F}) : {F : Mask // P F} :=
    ⟨A.val ∩ sec A.val (L A) ∩ sec A.val (R A) ∩ T (i+1),
      hinter _ _ (hinter _ _ (hinter _ _ A.property (h A).2.2.2.2.2.1)
        (h A).2.2.2.2.2.2) (ht (i+1))⟩
  let B : ℕ → {F : Mask // P F} :=
    Nat.rec (motive := fun _ => {F : Mask // P F}) ⟨T 0, ht 0⟩ next
  let F := fun k => (B k).val
  have eqn (k : ℕ) : F (k+1) =
      F k ∩ sec (F k) (L (B k)) ∩ sec (F k) (R (B k)) ∩ T (k+1) := rfl
  refine ⟨fun k => L (B k), fun k => R (B k), from_sections F (fun k => (h (B k)).1) ?_ ?_ ?_⟩
  · intro k
    cases k with
    | zero => exact Set.Subset.rfl
    | succ k => rw [eqn]; exact Set.inter_subset_right
  · apply antitone_nat_of_succ_le
    intro k
    rw [eqn]
    exact fun _ hx => hx.1.1.1
  · intro k s hs
    rw [eqn]
    rcases hs with rfl | rfl
    · exact ⟨(h (B k)).2.2.2.1, fun _ hx => hx.1.1.2⟩
    · exact ⟨(h (B k)).2.2.2.2.1, fun _ hx => hx.1.2⟩

end Idempotent_Ultrafilters.Words
