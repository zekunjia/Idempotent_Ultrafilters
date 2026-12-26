module

public import Idempotent_Ultrafilters.PrimaryExtraSubst

/-!
# Pair projections in the numerical term grammar

A double bounded search reads a coordinate of the unique pair. In particular
packing a block of quantifiers does not require an extra oracle or parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Term

def ifZero (t a b : Term) := iter a (b.rename (· + 2)) t

theorem eval_ifZero (t a b : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (t.ifZero a b).eval x B v =
      if t.eval x B v = 0 then a.eval x B v else b.eval x B v := by
  rw [ifZero,eval]
  cases t.eval x B v with
  | zero => rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    exact b.eval_rename x B (show Embeds (· + 2) v (n :: _ :: v) from fun _ => rfl)

def probe (right : Bool) (t : Term) :=
  ifZero ((pair (arg 2) (arg 0)).eqCode (t.rename (· + 4)))
    (arg (if right then 0 else 2)) (arg 1)

def row (right : Bool) (t : Term) :=
  iter (arg 1) (probe right t) (succ (t.rename (· + 2)))

def project (right : Bool) (t : Term) := iter zero (row right t) t.succ

private theorem scan (P : ℕ → Prop) [DecidablePred P] (a r : ℕ) (step : ℕ → ℕ → ℕ)
    (h : ∀ i y, step i y = if P i then r else y) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) a step n = if ∃ i < n, P i then r else a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.rec_add_one, h, ih]
    by_cases e : P n
    · rw [ite_eq_left e,ite_eq_left (show ∃ i < n+1, P i from ⟨n,Nat.lt_succ_self _,e⟩)]
    have k : (∃ i < n+1, P i) ↔ ∃ i < n, P i := by
      constructor
      · rintro ⟨i,hi,p⟩
        exact ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun eq => e (eq ▸ p)),p⟩
      · rintro ⟨i,hi,p⟩
        exact ⟨i,Nat.lt_succ_of_lt hi,p⟩
    simp only [e,k,ite_false]

theorem eval_project (right : Bool) (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (t.project right).eval x B v =
      if right then (t.eval x B v).unpair.2 else (t.eval x B v).unpair.1 := by
  let n := t.eval x B v
  let r := if right then n.unpair.2 else n.unpair.1
  have e (i y : ℕ) : (row right t).eval x B (i :: y :: v) =
      if ∃ j < n+1, Nat.pair i j = n then r else y := by
    rw [row,eval,eval,t.eval_rename x B
      (show Embeds (· + 2) v (i :: y :: v) from fun _ => rfl)]
    refine scan (fun j => Nat.pair i j = n) y r (fun j z => (probe right t).eval x B (j::z::i::y::v)) ?_ (n+1)
    intro j z
    simp only [probe,eval_ifZero,eval_eqCode,t.eval_rename x B
      (show Embeds (· + 4) v (j :: z :: i :: y :: v) from fun _ => rfl)]
    change (if Nat.pair i j = n then _ else z) = _
    by_cases e : Nat.pair i j = n
    · simp only [ite_eq_left e]
      unfold r
      rw [← e,Nat.unpair_pair]
      cases right <;> rfl
    · simp only [ite_eq_right e]
  have a : ∃ i < n+1, ∃ j < n+1, Nat.pair i j = n :=
    ⟨n.unpair.1,Nat.lt_succ_of_le (Nat.unpair_left_le n),n.unpair.2,
      Nat.lt_succ_of_le (Nat.unpair_right_le n),Nat.pair_unpair n⟩
  rw [project,eval,eval]
  exact (scan (fun i => ∃ j < n+1, Nat.pair i j = n) 0 r (fun i y => (row right t).eval x B (i::y::v)) e (n+1)).trans (ite_eq_left a)

end Idempotent_Ultrafilters.Primary.Term
