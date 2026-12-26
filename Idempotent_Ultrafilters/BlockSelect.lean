module

public import Idempotent_Ultrafilters.BlockBase

/-!
# Simultaneous block selection

A free idempotent allows one sequence to meet countably many large-set
requirements, with requirement number i holding for every nonempty sum
taken from the tail starting at i.
-/

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters.Blocks

private theorem all_sums (x : Stream' ℕ) (S : ℕ → Set ℕ)
    (hx : ∀ i, x i ∈ S i) (hd : ∀ i, S (i + 1) ⊆ S i)
    (hr : ∀ i, ∀ n ∈ S (i + 1), n + x i ∈ S i)
    {a : Stream' ℕ} {m : ℕ} (h : Hindman.FS a m) :
    ∀ i, a = Stream'.drop i x → m ∈ S i := by
  induction h with
  | head a =>
    rintro i rfl
    rw [Stream'.head_drop]
    exact hx i
  | of_tail a n _ ih =>
    rintro i rfl
    exact hd i (ih (i+1) (by rw [Stream'.tail_eq_drop, Stream'.drop_drop]))
  | cons a n _ ih =>
    rintro i rfl
    rw [Stream'.head_drop, Nat.add_comm]
    exact hr i n (ih (i+1) (by rw [Stream'.tail_eq_drop, Stream'.drop_drop]))

/-- Choose each new summand in the current large set and its set of returns.
The next large set retains both constraints, includes the next requirement,
and forces divisibility by a power of two above the latest occupied bit. -/
theorem select {U : Ultrafilter ℕ} (hf : Free U) (hi : Idempotent U)
    (A : ℕ → Set ℕ) (ha : ∀ i, A i ∈ U) :
    ∃ x, Block x ∧ ∀ i, FS x i ⊆ A i := by
  have h0 : ∀ᶠ n in U, n ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr (hf 0)
  have chooseElem (s : {s : Set ℕ // s ∈ U}) :
      ∃ n : ℕ, n ≠ 0 ∧ n ∈ s.val ∧ {m | m + n ∈ s.val} ∈ U := by
    have hs : ∀ᶠ n in U, n ∈ s.val := s.property
    exact (h0.and (hs.and ((hi _).mp s.property))).exists
  choose e hne he hret using chooseElem
  let next (i : ℕ) (s : {s : Set ℕ // s ∈ U}) : {s : Set ℕ // s ∈ U} :=
    ⟨A (i+1) ∩ (s.val ∩ ({m | m + e s ∈ s.val} ∩
      {m | 2 ^ (Binary.high (e s) + 1) ∣ m})),
      inter_mem (ha _) (inter_mem s.property (inter_mem (hret s)
        (hi.multiples (Nat.pow_pos (by decide)))))⟩
  let state := Nat.rec (motive := fun _ => {s : Set ℕ // s ∈ U}) ⟨A 0, ha 0⟩ next
  let S (i : ℕ) := (state i).val
  let x (i : ℕ) := e (state i)
  have hx (i : ℕ) : x i ∈ S i := he _
  have hn (i : ℕ) : x i ≠ 0 := hne _
  have hsub (i : ℕ) : S i ⊆ A i := by
    cases i with
    | zero => exact fun _ h => h
    | succ i => exact fun _ h => h.1
  have hd (i : ℕ) : S (i+1) ⊆ S i := fun _ h => h.2.1
  have hr (i : ℕ) : ∀ n ∈ S (i+1), n + x i ∈ S i := fun _ h => h.2.2.1
  have hm (i : ℕ) : ∀ n ∈ S (i+1), 2 ^ (Binary.high (x i) + 1) ∣ n :=
    fun _ h => h.2.2.2
  refine ⟨x, ⟨hn, ?_⟩, fun i _ h => hsub i (all_sums x S hx hd hr h i rfl)⟩
  intro i j hij
  have hanti : Antitone S := antitone_nat_of_succ_le hd
  exact (Binary.pow_dvd_iff (hn j)).mp (hm i _ (hanti hij (hx j)))

end Idempotent_Ultrafilters.Blocks
