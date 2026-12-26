module

public import Idempotent_Ultrafilters.UniverseReals

/-! # Finite computation records in a transitive setting -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set ZFSet.{0}}

theorem ordered_mem (h : TransitiveZF M) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    ZFSet.pair x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by simpa using h.pairing x hx x hx
  exact h.pairing _ hs _ (h.pairing _ hx _ hy)

theorem insert_mem (h : TransitiveZF M) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by simpa using h.pairing x hx x hx
  have hu := h.unions _ (h.pairing _ hs _ hy)
  rw [ZFSet.sUnion_pair] at hu
  have e : insert x y = ({x} : ZFSet) ∪ y := by ext; simp
  exact e.symm ▸ hu

def seen (x : ZFSet.{0}) (i j : ℕ) := ZFSet.pair (nat i) (nat j) ∈ x

theorem record_exists (h : TransitiveZF M) (f : ℕ → ℕ) (n : ℕ) :
    ∃ x ∈ M, ∀ i j, seen x i j ↔ i ≤ n ∧ j = f i := by
  have aux (k : ℕ) : ∃ x ∈ M, ∀ i j, seen x i j ↔ i < k ∧ j = f i := by
    induction k with
    | zero => exact ⟨∅,h.empty,fun i j => by simp [seen]⟩
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨_,insert_mem h (ordered_mem h (nat_mem_model h k)
        (nat_mem_model h (f k))) hx,fun i j => ?_⟩
      simp only [seen,ZFSet.mem_insert_iff,ZFSet.pair_inj,nat_inj.eq_iff]
      change i = k ∧ j = f k ∨ seen x i j ↔ _
      rw [he,Nat.lt_succ_iff,le_iff_lt_or_eq]
      grind
  simpa only [Nat.lt_succ_iff] using aux (n+1)

def Trace (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (a b c : ℕ) (x : ZFSet.{0}) :=
  seen x 0 (s a) ∧ ∀ i j, seen x i j →
    (i = b → j = c) ∧ (i < b → seen x (i+1) (t a j))

theorem trace_iff (h : TransitiveZF M) (s : ℕ → ℕ) (t f : ℕ → ℕ → ℕ)
    (h₀ : ∀ a, f a 0 = s a) (hs : ∀ a i, f a (i+1) = t a (f a i)) (a b c : ℕ) :
    (∃ x ∈ M, Trace s t a b c x) ↔ f a b = c := by
  constructor
  · rintro ⟨x,_,hz,he⟩
    have aux (i : ℕ) (hi : i ≤ b) : seen x i (f a i) := by
      induction i with
      | zero => rwa [h₀]
      | succ i ih =>
        rw [hs]
        exact (he _ _ (ih (Nat.le_of_succ_le hi))).2 hi
    exact (he b _ (aux b le_rfl)).1 rfl
  · rintro rfl
    obtain ⟨x,hx,hg⟩ := record_exists h (f a) b
    refine ⟨x,hx,(hg _ _).mpr ⟨Nat.zero_le _,(h₀ _).symm⟩,fun i j he => ?_⟩
    obtain ⟨_,rfl⟩ := (hg i j).mp he
    exact ⟨fun e => congrArg (f a) e,fun hlt => (hg _ _).mpr ⟨hlt,(hs _ _).symm⟩⟩

end Idempotent_Ultrafilters.Universe
