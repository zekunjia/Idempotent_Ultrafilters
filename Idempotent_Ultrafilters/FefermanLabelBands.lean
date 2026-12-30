module

public import Idempotent_Ultrafilters.FefermanBlocks

/-! # Real labels read on a block and initial pieces of a spare row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V}

def Allowed (c : V) (k n : ℕ) (p : V) : Prop :=
  ∀ z ∈ p, Row c z ∨ ∃ j b, bit k j b = z ∧ j.unpair.1 < n

def labels (_h : TransitiveZF M) (G : Set (P rows)) (c : V) (k : ℕ) : Labels :=
  fun n => {X | ∃ t ∈ M, ∀ m, m ∈ X ↔ ∃ p ∈ G,
    ZFSet.pair (Collapse.decode rows p).val (nat m) ∈ t ∧
      Allowed c k n (Collapse.decode rows p).val}

def agreement (G : Set (P rows)) (c : V) (k : ℕ) : Agreement :=
  fun n J => ∀ p, Allowed c k n (Collapse.decode rows p).val → (p ∈ J ↔ p ∈ G)

theorem Allowed.mono {c p : V} {k n m : ℕ} (a : Allowed c k n p) (e : n ≤ m) :
    Allowed c k m p := by
  intro z hz
  rcases a z hz with t|⟨j,b,r,d⟩
  · exact .inl t
  exact .inr ⟨j,b,r,lt_of_lt_of_le d e⟩

theorem agreement_mono (G : Set (P rows)) (c : V) (k n : ℕ) (J : Set (P rows))
    (a : agreement G c k (n+1) J) : agreement G c k n J :=
  fun p hp => a p (hp.mono (Nat.le_succ n))

end Idempotent_Ultrafilters.Universe.Feferman
