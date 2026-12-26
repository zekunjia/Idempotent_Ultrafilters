module

public import Idempotent_Ultrafilters.RawProductSite
public import Idempotent_Ultrafilters.UniverseSequence
public import Idempotent_Ultrafilters.CollapseSite

/-! # Reading a coded transition system along one collapse coordinate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

/-- The transition test is only required to be correct on state codes. -/
structure Machine (S : Site M P) (X : V) where
  emit : P → V → V
  next : P → V → P
  stays : ∀ p x, x ∈ X → emit p x ∈ X
  test : V → V → V → V → Prop
  law : ∀ p x y q, x ∈ X → y ∈ X →
    (test (S.code p) x y (S.code q) ↔ emit p x = y ∧ next p x = q)
  definable : ∀ {k} {a b c d : Env k → V}, Term M a → Term M b → Term M c → Term M d →
    Definable M (fun v => test (a v) (b v) (c v) (d v))

namespace Machine

variable (L : Machine S X) (p : P)

def state (f : ℕ → V) : ℕ → P
  | 0 => p
  | n+1 => L.next (state f n) (f n)

def output (f : ℕ → V) (n : ℕ) := L.emit (L.state p f n) (f n)

theorem output_mem {f : ℕ → V} (hf : ∀ i, f i ∈ X) (i : ℕ) :
    L.output p f i ∈ X := L.stays _ _ (hf i)

theorem agree {f g : ℕ → V} {n : ℕ} (e : ∀ i < n, f i = g i) :
    L.state p f n = L.state p g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,state,ih (fun i hi => e i (Nat.lt_succ_of_lt hi)),e n (Nat.lt_succ_self n)]

theorem agree_out {f g : ℕ → V} {n : ℕ} (e : ∀ i < n, f i = g i) :
    ∀ i < n, L.output p f i = L.output p g i := by
  intro i hi
  unfold output
  rw [L.agree p (fun j hj => e j (lt_trans hj hi)),e i hi]

def atIndex (X b : V) (i : ℕ) (x : V) :=
  ZFSet.pair (ZFSet.pair X (nat i)) x ∈ b

def Record (b c : V) (n : ℕ) (r t : V) :=
  ZFSet.pair (nat 0) (S.code p) ∈ t ∧
    ∀ i : ℕ, ∀ u ∈ S.carrier, ZFSet.pair (nat i) u ∈ t →
      (i = n → u = r) ∧ (i < n → ∃ x ∈ X, atIndex X b i x ∧
        ∃ y ∈ X, atIndex X c i y ∧ ∃ v ∈ S.carrier, L.test u x y v ∧
          ZFSet.pair (nat (i+1)) v ∈ t)

def Runs (b c : V) (n : ℕ) (r : V) := ∃ t ∈ M, L.Record p b c n r t

end Machine

end Wire

end Idempotent_Ultrafilters.Universe
