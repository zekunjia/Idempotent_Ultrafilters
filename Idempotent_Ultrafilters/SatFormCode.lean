module

public import Idempotent_Ultrafilters.JumpValues

/-!
# Numerical codes for first-order formulas

The predicate tag and every unused tag have the same interpretation.
Thus even a noncanonical code has a structural induction principle.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

def eqn (t u : ℕ) := Nat.pair 0 (Nat.pair t u)
def less (t u : ℕ) := Nat.pair 1 (Nat.pair t u)
def pred (t : ℕ) := Nat.pair 2 t
def neg (p : ℕ) := Nat.pair 3 p
def both (p q : ℕ) := Nat.pair 4 (Nat.pair p q)
def quant (i p : ℕ) := Nat.pair 5 (Nat.pair i p)

private theorem binary_pr (k : ℕ) : Primrec₂ fun p q => Nat.pair k (Nat.pair p q) :=
  (Primrec₂.natPair.comp (Primrec.const k)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂

theorem eqn_pr : Primrec₂ eqn := binary_pr 0
theorem less_pr : Primrec₂ less := binary_pr 1
theorem pred_pr : Primrec pred := Primrec₂.natPair.comp (Primrec.const 2) Primrec.id
theorem neg_pr : Primrec neg := Primrec₂.natPair.comp (Primrec.const 3) Primrec.id
theorem both_pr : Primrec₂ both := binary_pr 4
theorem quant_pr : Primrec₂ quant := binary_pr 5

theorem formula_induction (P : ℕ → Prop)
    (he : ∀ t u, P (eqn t u)) (hl : ∀ t u, P (less t u))
    (hp : ∀ k t, k = 2 ∨ 6 ≤ k → P (Nat.pair k t))
    (hn : ∀ p, P p → P (neg p)) (hb : ∀ p q, P p → P q → P (both p q))
    (hq : ∀ i p, P p → P (quant i p)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨k,t,rfl⟩ : ∃ k t, Nat.pair k t = n :=
      ⟨_,_,Nat.pair_unpair n⟩
    obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = t :=
      ⟨_,_,Nat.pair_unpair t⟩
    by_cases d : k = 2 ∨ 6 ≤ k
    · exact hp _ _ d
    have e : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl
    · exact he i j
    · exact hl i j
    · exact hn _ (ih _ (Jump.Prefix.operand _ (by decide)))
    · have h := Jump.Prefix.operand (Nat.pair i j) (k := 4) (by decide)
      exact hb i j (ih _ ((Nat.left_le_pair i j).trans_lt h))
        (ih _ ((Nat.right_le_pair i j).trans_lt h))
    · exact hq i j (ih _ ((Nat.right_le_pair i j).trans_lt
        (Jump.Prefix.operand _ (by decide))))

end Idempotent_Ultrafilters.Higher.Internal.SatLang
