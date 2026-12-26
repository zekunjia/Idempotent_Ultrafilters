module

public import Idempotent_Ultrafilters.MassWindow
public import Idempotent_Ultrafilters.MassStreamCode

/-! # Definability of finite-window probability bounds -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter

variable {X : V} {v : V → ℝ} {R : ℕ → ℕ → V}

def Solves (v : V → ℝ) (R : ℕ → ℕ → V) (k : ℕ) :=
  ∃ n, ∀ᶠ i in atTop, frac k k < v (R n i)

theorem frac_diag (k : ℕ) : frac k k = 1 - 1 / ((k : ℝ) + 1) := by
  unfold frac
  field_simp
  ring

theorem solves_bound {ε : ℝ} {k : ℕ} (hk : 1 / ((k : ℝ) + 1) < ε)
    (ok : Solves v R k) : ∃ n, ∀ᶠ i in atTop, 1 - ε < v (R n i) := by
  obtain ⟨n,hn⟩ := ok
  exact ⟨n,hn.mono fun i hi => (by rw [frac_diag] at hi; linarith)⟩

theorem exhausts_iff : Exhausts v R ↔ ∀ k, Solves v R k := by
  constructor
  · intro h k
    unfold Solves
    rw [frac_diag]
    exact h _ (by positivity)
  · intro h ε he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    exact solves_bound hk (h k)

def WindowTerm (M : Set V) (E : V → ℕ → ℕ → V) :=
  ∀ {k} {a : Env k → V} {n i : Env k → ℕ}, Term M a → Number M n → Number M i →
    Term M fun v => E (a v) (n v) (i v)

theorem solves_def (h : TransitiveZF M) (mx : X ∈ M) {E : V → ℕ → ℕ → V}
    (te : WindowTerm M E) {k} {c a : Env k → V} {n : Env k → ℕ}
    (tc : Term M c) (ta : Term M a) (tn : Number M n) :
    Definable M fun v => Solves (tableWeight X (c v)) (E (a v)) (n v) := by
  simp only [Solves,eventually_atTop]
  apply exNat h
  apply exNat h
  apply allNat h
  have i := (first M (k+2)).num h
  apply (Diagonal.le ((first M (k+1)).num h).lift i).imp
  have x := te ta.weaken.weaken.weaken ((first M k).num h).lift.lift i
  have j := tn.lift.lift.lift
  exact (Cut.fraction h j j).lt (tableWeight_cut h (Term.param mx) tc.weaken.weaken.weaken x) h

end Idempotent_Ultrafilters.Universe.Mass
