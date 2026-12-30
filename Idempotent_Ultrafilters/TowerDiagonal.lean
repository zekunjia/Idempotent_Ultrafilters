module

public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseInfinite

/-! # A uniform diagonal for a sequence of predicates on natural numbers

For each stage n use the least m ≥ n meeting the first n+1 requirements.
A stage without such a witness contributes no point. The construction is
therefore total even for parameters not satisfying the infinitude hypotheses. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set
open scoped Classical

variable {M : Set V} {k : ℕ} {P : ℕ → ℕ → Prop}

def diagGood (P : ℕ → ℕ → Prop) (n m : ℕ) := n ≤ m ∧ ∀ j ≤ n, P j m

def diag (P : ℕ → ℕ → Prop) :=
  {m | ∃ n, diagGood P n m ∧ ∀ i < m, ¬ diagGood P n i}

private theorem diag_exists (e : ∀ n, {m | ∀ j ≤ n, P j m}.Infinite) (n : ℕ) :
    ∃ m, diagGood P n m :=
  Diagonal.high (e n) n

theorem diag_infinite (e : ∀ n, {m | ∀ j ≤ n, P j m}.Infinite) :
    (diag P).Infinite := by
  apply infinite_of_forall_exists_gt
  intro n
  have a := diag_exists e (n+1)
  exact ⟨Nat.find a,⟨n+1,(Nat.find_eq_iff a).mp rfl⟩,(Nat.find_spec a).1⟩

theorem diag_almost (e : ∀ n, {m | ∀ j ≤ n, P j m}.Infinite) (j : ℕ) :
    (diag P \ {m | P j m}).Finite := by
  apply ((finite_Iio j).image (fun n => Nat.find (diag_exists e n))).subset
  rintro m ⟨⟨n,a,b⟩,c⟩
  exact ⟨n,lt_of_not_ge fun d => c (a.2 j d),(Nat.find_eq_iff _).mpr ⟨a,b⟩⟩

theorem diag_term (h : TransitiveZF M) {Q : Env k → ℕ → ℕ → Prop}
    (d : ∀ {l : ℕ} (ρ : Fin k → Fin l) {a b : Env l → ℕ}, Number M a → Number M b →
      Definable M (fun v => Q (v ∘ ρ) (a v) (b v))) :
    RealTerm M (fun v => diag (Q v)) := by
  have g {l : ℕ} (ρ : Fin k → Fin l) {a b : Env l → ℕ}
      (ha : Number M a) (hb : Number M b) :
      Definable M (fun v => diagGood (Q (v ∘ ρ)) (a v) (b v)) := by
    apply (Diagonal.le ha hb).and
    apply allNat h
    have j := (first M l).num h
    exact (Diagonal.le j ha.lift).imp (d (Fin.succ ∘ ρ) j hb.lift)
  unfold diag
  apply realAbstraction h
  apply exNat h
  have n := (first M (k+1)).num h
  have m := ((first M k).num h).lift
  apply (g (fun i => i.succ.succ) n m).and
  apply allNat h
  have i := (first M (k+2)).num h
  exact ((i.mem m.lift).congr (fun _ _ => nat_mem)).imp
    (g (fun j => j.succ.succ.succ) n.lift i).neg

end Idempotent_Ultrafilters.Universe.Tower
