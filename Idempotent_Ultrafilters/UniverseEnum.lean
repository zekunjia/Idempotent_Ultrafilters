module

public import Idempotent_Ultrafilters.UniverseDiagonal

/-!
# Internal increasing enumeration of infinite real sets

The starting point is the least member; each subsequent point is the
least strictly larger member. The internal orbit records this entire
enumeration. Looking at the first term at least as large as a given
member shows that the enumeration skips none.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open scoped Classical

variable {M : Set V}

private theorem least {P : ℕ → ℕ → Prop} (he : ∀ i, ∃ j, P i j)
    (i j : ℕ) (e : P i j) : Diagonal.pick he i ≤ j := Nat.find_min' (he i) e

private theorem first_reach {f : ℕ → ℕ} (ht : StrictMono f) (n : ℕ) :
    ∃ k : ℕ, n ≤ f k ∧ ∀ i < k, f i < n := by
  have he : ∃ i, n ≤ f i := ⟨n,ht.id_le n⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hi => lt_of_not_ge (Nat.find_min he hi)⟩

theorem enumerate_real (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ f : ℕ → ℕ, omegaGraph (fun i => nat (f i)) ∈ M ∧ StrictMono f ∧ Set.range f = A := by
  let P (i j : ℕ) := i < j ∧ j ∈ A
  have hp : Diagonal.BinaryTest M P := by
    intro k a b hu hv
    have t : RealTerm M (fun _ : Env k => A) := Term.param ha
    exact ((hu.mem hv).congr fun _ _ => nat_mem).and (FilterTest.digit hv t)
  have he (i : ℕ) : ∃ j, P i j := Diagonal.high hi (i+1)
  let step := Diagonal.pick he
  let F (x : V) := nat (step (num x))
  have hm : Endomap M F := fun ht => Diagonal.least h hp he (ht.num h)
  have start : ∃ n, n ∈ A := hi.nonempty
  let f := Nat.rec (motive := fun _ => ℕ) (Nat.find start) (fun _ a => step a)
  have next (i : ℕ) : f (i+1) = step (f i) := rfl
  have hs (i : ℕ) : nat (f (i+1)) = F (nat (f i)) := by simp [F,next]
  have ht : StrictMono f := strictMono_nat_of_lt_succ fun i =>
    (Diagonal.pick_spec he (f i)).1
  refine ⟨f,orbit_mem h hm (nat_mem_model h (f 0)) rfl hs,ht,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    cases i with
    | zero => exact Nat.find_spec start
    | succ i => exact (Diagonal.pick_spec he (f i)).2
  · intro n hn
    obtain ⟨k,hk,hfirst⟩ := first_reach ht n
    refine ⟨k,le_antisymm ?_ hk⟩
    cases k with
    | zero => exact Nat.find_min' start hn
    | succ i =>
      have prev : f i < n := hfirst i (Nat.lt_succ_self _)
      exact least he (f i) n ⟨prev,hn⟩

end Idempotent_Ultrafilters.Universe
