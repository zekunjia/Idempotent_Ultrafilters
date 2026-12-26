module

public import Idempotent_Ultrafilters.Search

/-!
# A descending basis for the recursive reals

At stage i the basis keeps the positive side of the i-th test if that
side is unbounded, and otherwise keeps the negative side. Each stage's
decisions can be certified by a finite numerical trace. The trace check
needs number quantification only, not a set coding an infinite run.
-/

@[expose] public section

open Set Nat.Partrec Denumerable

namespace Idempotent_Ultrafilters.Higher

namespace Basis

def Unbounded (X : Set ℕ) : Prop := ∀ k, ∃ n > k, n ∈ X

variable (A : ℕ → Set ℕ)

def next (X Y : Set ℕ) : Set ℕ := {n | n ∈ X ∧ (n ∈ Y ↔ Unbounded (X ∩ Y))}

theorem next_unbounded {X Y : Set ℕ} (h : Unbounded X) : Unbounded (next X Y) := by
  by_cases e : Unbounded (X ∩ Y)
  · intro k
    obtain ⟨n, hn, hx, hy⟩ := e k
    exact ⟨n, hn, hx, iff_of_true hy e⟩
  · have hb : ∃ k, ∀ n > k, n ∉ X ∩ Y := by
      unfold Unbounded at e
      push Not at e
      exact e
    obtain ⟨k, hk⟩ := hb
    intro t
    obtain ⟨n, hn, hx⟩ := h (max k t)
    obtain ⟨hkn, htn⟩ := max_lt_iff.mp hn
    exact ⟨n, htn, hx, iff_of_false (fun hy => hk n hkn ⟨hx, hy⟩) e⟩

def stage : ℕ → Set ℕ
  | 0 => univ
  | i+1 => next (stage i) (A i)

theorem unbounded (i : ℕ) : Unbounded (stage A i) := by
  induction i with
  | zero => exact fun k => ⟨k+1, Nat.lt_succ_self _, mem_univ _⟩
  | succ i ih => exact next_unbounded ih

theorem decreasing : Antitone (stage A) :=
  antitone_nat_of_succ_le fun _ _ h => h.1

def accepts (X : Set ℕ) : Prop := ∃ i, stage A i ⊆ X

theorem accepts_upward {X Y : Set ℕ} (h : accepts A X) (hle : X ⊆ Y) :
    accepts A Y := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.trans hle⟩

theorem accepts_inter {X Y : Set ℕ} (h : accepts A X) (g : accepts A Y) :
    accepts A (X ∩ Y) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨max i j, subset_inter ((decreasing A (le_max_left _ _)).trans hi)
    ((decreasing A (le_max_right _ _)).trans hj)⟩

theorem accepts_unbounded {X : Set ℕ} (h : accepts A X) : Unbounded X := by
  obtain ⟨i, hi⟩ := h
  intro k
  obtain ⟨n, hn, hx⟩ := unbounded A i k
  exact ⟨n, hn, hi hx⟩

theorem accepts_either (i : ℕ) : accepts A (A i) ∨ accepts A (A i)ᶜ := by
  by_cases e : Unbounded (stage A i ∩ A i)
  · exact .inl ⟨i+1, fun _ h => h.2.mpr e⟩
  · exact .inr ⟨i+1, fun _ h hy => e (h.2.mp hy)⟩

/-- A finite trace is encoded by iterated pairing. A zero marks a
positive decision. The rest of the numeral after the trace is ignored. -/
def entry (w i : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i).unpair.1

theorem encode (s : ℕ) (f : ℕ → ℕ) : ∃ w, ∀ i < s, entry w i = f i := by
  induction s generalizing f with
  | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ s ih =>
    obtain ⟨w, hw⟩ := ih (fun n => f (n+1))
    have tail (i : ℕ) :
        Nat.rec (motive := fun _ => ℕ) (Nat.pair (f 0) w) (fun _ z => z.unpair.2) (i+1) =
        Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i := by
      induction i with
      | zero => simp
      | succ i ih => exact congrArg (fun z : ℕ => z.unpair.2) ih
    refine ⟨Nat.pair (f 0) w, ?_⟩
    rintro (_|i) hi
    · simp [entry]
    · simp only [entry, tail]
      exact hw i (Nat.lt_of_succ_lt_succ hi)

def cell (w s : ℕ) : Set ℕ := {n | ∀ i < s, n ∈ A i ↔ entry w i = 0}

def valid (w s : ℕ) : Prop :=
  ∀ i < s, entry w i = 0 ↔ Unbounded (cell A w i ∩ A i)

theorem cell_succ (w i n : ℕ) :
    n ∈ cell A w (i+1) ↔ n ∈ cell A w i ∧ (n ∈ A i ↔ entry w i = 0) := by
  refine ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self _)⟩, ?_⟩
  rintro ⟨h, g⟩ j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
  · exact h j h'
  · exact g

theorem valid_eq {w s : ℕ} (hv : valid A w s) : cell A w s = stage A s := by
  induction s with
  | zero => ext; simp [cell, stage]
  | succ s ih =>
    have he := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    ext n
    rw [cell_succ, hv s (Nat.lt_succ_self _), he]
    rfl

theorem valid_exists (s : ℕ) : ∃ w, valid A w s := by
  classical
  obtain ⟨w, hw⟩ := encode s
    (fun i => if Unbounded (stage A i ∩ A i) then 0 else 1)
  refine ⟨w, ?_⟩
  induction s with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ s ih =>
    have hv := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact hv i h'
    · rw [valid_eq A hv, hw i hi]
      simp

/-- The finite-trace description eliminates recursion on sets from
membership in the generated family. -/
theorem accepts_iff_trace (X : Set ℕ) : accepts A X ↔
    ∃ s w, valid A w s ∧ ∀ n, n ∈ cell A w s → n ∈ X := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw⟩ := valid_exists A s
    exact ⟨s, w, hw, fun _ hn => hs (valid_eq A hw ▸ hn)⟩
  · rintro ⟨s, w, hw, h⟩
    exact ⟨s, fun n hn => h n ((valid_eq A hw).symm ▸ hn)⟩

end Basis

def zeros (f : ℕ → ℕ) : Set ℕ := {n | f n = 0}

/-- The zero set of a program if it is total, and the empty set otherwise.
All occurrences of computation are bounded evaluations with a number
quantifier for the bound. -/
def tests (e : ℕ) : Set ℕ :=
  {n | (∀ m, ∃ t y, y ∈ Code.evaln t (ofNat Code e) m) ∧
    ∃ t, 0 ∈ Code.evaln t (ofNat Code e) n}

theorem tests_cover (f : recursiveReals.Real) : ∃ e, tests e = zeros f.val := by
  obtain ⟨e, he⟩ := exists_index f
  have tot (m : ℕ) : ∃ t y, y ∈ Code.evaln t (ofNat Code e) m := by
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp (he m)
    exact ⟨t, _, ht⟩
  refine ⟨e, ?_⟩
  ext n
  constructor
  · exact fun h => Part.mem_unique (he n) (Code.evaln_complete.mpr h.2)
  · intro h
    refine ⟨tot, Code.evaln_complete.mp ?_⟩
    rw [← show f.val n = 0 from h]
    exact he n

open scoped Classical in
noncomputable def recursiveUF (f : recursiveReals.Real) : ℕ :=
  if Basis.accepts tests (zeros f.val) then 0 else 1

theorem recursiveUF_iff (f : recursiveReals.Real) :
    recursiveUF f = 0 ↔ Basis.accepts tests (zeros f.val) := by simp [recursiveUF]

theorem recursiveUF_free : recursiveReals.FreeUF recursiveUF := by
  have cap (f g : recursiveReals.Real) :
      zeros (recursiveReals.cap f g).val = zeros f.val ∩ zeros g.val := by
    ext n
    change max (f.val n) (g.val n) = 0 ↔ f.val n = 0 ∧ g.val n = 0
    omega
  constructor
  · intro f
    obtain ⟨e, he⟩ := tests_cover f
    have bar : zeros (recursiveReals.bar f).val = (zeros f.val)ᶜ := by
      ext n
      change 1 - f.val n = 0 ↔ ¬ f.val n = 0
      omega
    rw [recursiveUF_iff, recursiveUF_iff, bar, ← he]
    exact Basis.accepts_either tests e
  · intro f g
    rw [recursiveUF_iff, recursiveUF_iff, cap]
    exact fun h => Basis.accepts_upward tests h inter_subset_right
  · intro f g
    rw [recursiveUF_iff, recursiveUF_iff, recursiveUF_iff, cap]
    exact Basis.accepts_inter tests
  · intro f h
    exact Basis.accepts_unbounded tests ((recursiveUF_iff f).mp h)
  · intro f
    have sign : zeros (recursiveReals.sign f).val = zeros f.val := by
      ext n
      change min (f.val n) 1 = 0 ↔ f.val n = 0
      omega
    unfold recursiveUF
    split <;> split
    · rfl
    · rename_i h hn
      exact (hn (sign.symm ▸ h)).elim
    · rename_i hn h
      exact (hn (sign ▸ h)).elim
    · rfl

theorem recursiveUF_search : ∃ μ, recursiveReals.Searches μ := by
  obtain ⟨μ, _, hμ⟩ := recursiveReals.search
    (recursiveReals.choice_to_search recursiveReals.choice_full)
    (mem_univ _) recursiveUF_free
  exact ⟨μ, hμ⟩

end Idempotent_Ultrafilters.Higher
