module

public import Idempotent_Ultrafilters.RelProfileClosed

/-! # Finite searches for two profiles along a designated real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName
open scoped symmDiff

def Search (K : Bool → V) (b c : Bool) (A X : Set ℕ) (n : ℕ) (z : ℕ → ℕ) : Prop :=
  RelWitness K b (bits z 0) (bits z 2) ∧
  RelWitness K c (bits z 1) (bits z 3) ∧
  ∀ i < n, (i ∈ bits z 0 ∆ bits z 1 ↔ i ∈ A) ∧ i ≤ cutoff z i ∧ cutoff z i ∈ X ∧
    ∀ j ≤ i, Bases.cell j (cutoff z i) ∈ bits z 2 ∧ Bases.cell j (cutoff z i) ∈ bits z 3

variable {M : Set V} {K : Bool → V} {A X : Set ℕ}

theorem search_def (h : TransitiveZF M) (wk : ∀ b, K b ∈ M)
    (ha : A ∈ reals M) (hx : X ∈ reals M) (b c : Bool)
    {l : ℕ} {n : Env l → ℕ} {g : Env l → Set ℕ} (hn : Number M n) (hg : RealTerm M g) :
    Definable M fun v => Search K b c A X (n v) (Recovery.decode (g v)) := by
  have t := track_term h hg
  unfold Search
  apply (((t 0).pair (t 2) h).mem (Term.param (wk b))).and
  apply (((t 1).pair (t 3) h).mem (Term.param (wk c))).and
  apply allNat h
  have i := (first M l).num h
  have a : RealTerm M (fun _ : Env (l+1) => A) := Term.param ha
  have x : RealTerm M (fun _ : Env (l+1) => X) := Term.param hx
  have four : Number M (fun _ : Env (l+1) => 4) := Term.param (nat_mem_model h 4)
  have d := Recovery.decode_term h hg.weaken (numbered h four i)
  apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
  apply ((FilterTest.digit i (symm_term h (t 0) (t 1)).weaken).iff (FilterTest.digit i a)).and
  apply (Diagonal.le i d).and
  apply (FilterTest.digit d x).and
  apply allNat h
  have j := (first M (l+1)).num h
  have m := numbered h j d.lift
  exact (Diagonal.le j i.lift).imp ((FilterTest.digit m (t 2).weaken.weaken).and
    (FilterTest.digit m (t 3).weaken.weaken))

end Idempotent_Ultrafilters.Universe.Rel.Profile
