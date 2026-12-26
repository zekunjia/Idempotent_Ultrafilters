module

public import Idempotent_Ultrafilters.BlockTower

/-!
# Coding descending additive bases

An additive basis is a decreasing sequence of nonempty sets of positive
numbers. Every element of a row translates some row back into that row.
Finite-sums tails are examples. Working with these weaker conditions allows
us to check candidates directly with arithmetic on the rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Bases

open Filter Set Blocks

/-- A pairing polynomial. The unused coordinates in a code can be ignored. -/
def cell (i j : ℕ) := (i+j) * (i+j) + i

private theorem cell_lt {i j k l : ℕ} (h : i+j < k+l) : cell i j < cell k l := by
  have hsq := Nat.mul_self_le_mul_self (show i+j+1 ≤ k+l from h)
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
  unfold cell
  omega

theorem cell_injective {i j k l : ℕ} (h : cell i j = cell k l) : i = k ∧ j = l := by
  rcases lt_trichotomy (i+j) (k+l) with hl | he | hg
  · exact (cell_lt hl).ne h |>.elim
  · unfold cell at h
    rw [he] at h
    omega
  · exact (cell_lt hg).ne h.symm |>.elim

def row (S : Set ℕ) (i : ℕ) : Set ℕ := {j | cell i j ∈ S}

def pack (f : ℕ → Set ℕ) : Set ℕ := {m | ∃ i j, m = cell i j ∧ j ∈ f i}

@[simp] theorem row_pack (f : ℕ → Set ℕ) (i : ℕ) : row (pack f) i = f i := by
  ext j
  constructor
  · rintro ⟨k, l, h, he⟩
    obtain ⟨rfl, rfl⟩ := cell_injective h
    exact he
  · exact fun h => ⟨i, j, rfl, h⟩

def Basis (S : Set ℕ) : Prop :=
  (∀ i, ∃ n, n ∈ row S i) ∧
  (∀ i, 0 ∉ row S i) ∧
  (∀ i j : ℕ, ¬ j < i → ∀ n, n ∈ row S j → n ∈ row S i) ∧
  ∀ i a, a ∈ row S i → ∃ j, ∀ b, b ∈ row S j → a + b ∈ row S i

def Below (S T : Set ℕ) : Prop :=
  ∀ i, ∃ j, ∀ n, n ∈ row S j → n ∈ row T i

def Positive (S A : Set ℕ) : Prop := ∀ n, n ∈ row S 0 → n ∈ A

def Decides (S A : Set ℕ) : Prop := Positive S A ∨ ∀ n, n ∈ row S 0 → n ∉ A

theorem Below.refl (S : Set ℕ) : Below S S := fun i => ⟨i, fun _ h => h⟩

theorem Basis.of_block {x : ℕ → ℕ} (h : Block x) : Basis (pack (FS x)) := by
  unfold Basis
  simp only [row_pack]
  refine ⟨fun i => ⟨_, Hindman.FS.head (Stream'.drop i x)⟩, h.nonzero,
    fun _ _ hij _ hn => tail_mono x (le_of_not_gt hij) hn, ?_⟩
  intro i a ha
  obtain ⟨m, hm⟩ := Hindman.FS.add (show Hindman.FS (Stream'.drop i x) a from ha)
  refine ⟨i + m, fun b hb => hm b ?_⟩
  exact (congrArg (fun s : Stream' ℕ => Hindman.FS s b) (Stream'.drop_drop m i x)).symm ▸
    (show Hindman.FS (Stream'.drop (i+m) x) b from hb)

theorem Basis.mono {S : Set ℕ} (h : Basis S) {i j : ℕ} (hij : i ≤ j) :
    row S j ⊆ row S i := fun _ hn => h.2.2.1 i j (not_lt_of_ge hij) _ hn

variable {ι : Type} {f : ι → Set ℕ}

/-- A directed family of coded bases has a common free idempotent. -/
theorem common_basis (hb : ∀ i, Basis (f i))
    (hd : ∀ i j, ∃ k, Below (f k) (f i) ∧ Below (f k) (f j)) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ∀ i n, row (f i) n ∈ U := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    obtain ⟨U, hf, hi⟩ := exists_free_idempotent
    exact ⟨U, hf, hi, fun i => (h.false i).elim⟩
  | inr h =>
    let t (p : ι × ℕ) := row (f p.1) p.2
    have ht : Directed (· ⊇ ·) t := by
      rintro ⟨i, n⟩ ⟨j, m⟩
      obtain ⟨k, ha, hb'⟩ := hd i j
      obtain ⟨a, ha⟩ := ha n
      obtain ⟨b, hb'⟩ := hb' m
      exact ⟨(k, max a b), fun x hx => ha x ((hb k).mono (le_max_left a b) hx),
        fun x hx => hb' x ((hb k).mono (le_max_right a b) hx)⟩
    have hr : ∀ i, ∀ a ∈ t i, ∃ j, ∀ b ∈ t j, a + b ∈ t i := by
      rintro ⟨i, n⟩ a ha
      obtain ⟨m, hm⟩ := (hb i).2.2.2 n a ha
      exact ⟨(i, m), hm⟩
    obtain ⟨U, hi, hu⟩ := common_idempotent t ht (fun p => (hb p.1).1 p.2) hr
    refine ⟨U, ?_, hi, fun i n => hu (i, n)⟩
    intro n hn
    obtain ⟨i⟩ := h
    obtain ⟨a, ha, hp, hdvd⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem hn (inter_mem (hu (i, 0)) (hi.multiples (Nat.succ_pos n))))
    change a = n at ha
    subst a
    have hn0 : n ≠ 0 := fun e => (hb i).2.1 0 (e ▸ hp)
    exact Nat.not_succ_le_self n (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)

/-- One more decision can be made below countably many prior bases. -/
theorem extend [Countable ι] (hb : ∀ i, Basis (f i))
    (hd : ∀ i j, ∃ k, Below (f k) (f i) ∧ Below (f k) (f j)) (A : Set ℕ) :
    ∃ S, Basis S ∧ Decides S A ∧ ∀ i, Below S (f i) := by
  classical
  obtain ⟨U, hf, hi, hu⟩ := common_basis hb hd
  let B := if A ∈ U then A else Aᶜ
  have hB : B ∈ U := by
    unfold B
    split
    · assumption
    · exact Ultrafilter.compl_mem_iff_notMem.mpr ‹A ∉ U›
  let t := fun p : ι × ℕ => row (f p.1) p.2
  obtain ⟨g, hg⟩ := ((countable_range t).insert B).exists_eq_range (insert_nonempty _ _)
  have hg' (n : ℕ) : g n ∈ U := by
    have hm : g n ∈ insert B (range t) := hg.symm ▸ mem_range_self n
    rcases hm with h | ⟨p, hp⟩
    · exact h.symm ▸ hB
    · exact hp ▸ hu p.1 p.2
  obtain ⟨x, hx, hs⟩ := select hf hi (fun n => B ∩ g n) (fun n => inter_mem hB (hg' n))
  refine ⟨pack (FS x), .of_block hx, ?_, fun i k => ?_⟩
  · have sub : row (pack (FS x)) 0 ⊆ B := by
      rw [row_pack]
      exact (hs 0).trans inter_subset_left
    unfold B at sub
    split at sub
    · exact Or.inl fun _ hn => sub hn
    · exact Or.inr fun _ hn => sub hn
  · have hm : row (f i) k ∈ range g := by
      rw [← hg]
      exact Or.inr ⟨(i,k),rfl⟩
    obtain ⟨n, hn⟩ := hm
    refine ⟨n, ?_⟩
    rw [row_pack, ← hn]
    exact fun _ h => (hs n h).2

end Idempotent_Ultrafilters.Bases
