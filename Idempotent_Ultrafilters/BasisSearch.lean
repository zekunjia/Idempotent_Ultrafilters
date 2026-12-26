module

public import Idempotent_Ultrafilters.UniverseSearchTree
public import Idempotent_Ultrafilters.UniversePaths

/-! # Choice-free reflection for numerical search trees

A surviving subgraph of a numerical tree has a canonical next step:
take the least number among its successors. Thus no choice principle
for arbitrary families in the model is necessary.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName

variable {M : Set V}

theorem numeric_path (h : TransitiveZF M) {R : ℕ → ℕ → Prop}
    (d : Diagonal.BinaryTest M R) {f : ℕ → ℕ} (e : ∀ i, R (f i) (f (i+1))) :
    ∃ g : ℕ → ℕ, Unary M g ∧ g 0 = f 0 ∧ ∀ i, R (g i) (g (i+1)) := by
  obtain ⟨L,hl,el⟩ := relation_set h h.infinity h.infinity
    (R := fun x y => R (num x) (num y)) (d ((first M 1).num h) ((first M 0).num h).lift)
  have edges (i) : ZFSet.pair (nat (f i)) (nat (f (i+1))) ∈ L :=
    (el _).mpr ⟨_,nat_mem_omega _,_,nat_mem_omega _,by simpa using e i,rfl⟩
  obtain ⟨B,mb,b0,serial⟩ := live_of_path h h.infinity hl
    (f := fun i => nat (f i)) (fun _ => nat_mem_omega _) edges
  let P (i j : ℕ) := nat i ∈ B → nat j ∈ B ∧ R i j
  have p : Diagonal.BinaryTest M P := fun hi hj =>
    (hi.mem (Term.param mb)).imp ((hj.mem (Term.param mb)).and (d hi hj))
  have total (i : ℕ) : ∃ j, P i j := by
    by_cases hi : nat i ∈ B
    · obtain ⟨_,y,hy,edge⟩ := serial _ hi
      obtain ⟨j,rfl⟩ := mem_omega.mp (serial y hy).1
      obtain ⟨x,_,y,_,link,pair⟩ := (el _).mp edge
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp pair
      exact ⟨j,fun _ => ⟨hy,by simpa using link⟩⟩
    · exact ⟨0,fun e => (hi e).elim⟩
  let g (n : ℕ) := (Diagonal.pick total)^[n] (f 0)
  have step (n : ℕ) : g (n+1) = Diagonal.pick total (g n) := Function.iterate_succ_apply' ..
  have live (i : ℕ) : nat (g i) ∈ B := by
    induction i with
    | zero => exact b0
    | succ i ih => rw [step]; exact (Diagonal.pick_spec total _ ih).1
  refine ⟨g,?_,rfl,fun i => ?_⟩
  · have it : Binary M (fun _ n => g n) := iteration h (s := fun _ => f 0)
      (t := fun _ j => Diagonal.pick total j)
      (fun _ => Term.param (nat_mem_model h _)) (fun _ j => Diagonal.least h p total j)
      (fun _ n => g n) (fun _ => rfl) (fun _ => step)
    intro n x hn
    exact it hn hn
  · rw [step]
    exact (Diagonal.pick_spec total _ (live i)).2

theorem numerical_search (h : TransitiveZF M) {Q : ℕ → (ℕ → ℕ) → Prop}
    (d : ∀ {k} {i : Env k → ℕ}, Number M i →
      Definable M (fun v => Q (size (i v)) (entry (i v))))
    (loc : ∀ n s t, (∀ i < n, s i = t i) → (Q n s ↔ Q n t))
    (down : ∀ n m s, n ≤ m → Q m s → Q n s)
    {s : ℕ → ℕ} (e : ∀ n, Q n s) :
    ∃ z, Unary M z ∧ ∀ n, Q n z := by
  let R (i j : ℕ) := extendsByOne j i ∧ Q (size j) (entry j)
  have dr : Diagonal.BinaryTest M R := fun a b => (extendsByOne_def h b a).and (d b)
  choose f len vals using node_exists s
  have step (n : ℕ) : R (f n) (f (n+1)) := by
    refine ⟨⟨by rw [len,len],?_⟩,?_⟩
    · rw [len]
      exact fun i hi => (vals (n+1) i (Nat.lt_succ_of_lt hi)).trans (vals n i hi).symm
    · rw [len]
      exact (loc _ _ _ (vals (n+1))).mpr (e _)
  obtain ⟨g,ug,g0,link⟩ := numeric_path h dr step
  have length (n : ℕ) : size (g n) = n := by
    induction n with
    | zero => rw [g0,len]
    | succ n ih => rw [(link n).1.1,ih]
  let z (i : ℕ) := entry (g (i+1)) i
  have agree (n i : ℕ) (hi : i < n) : entry (g n) i = z i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hi ih => exact ((link n).1.2 i (by rwa [length])).trans ih
  refine ⟨z,fun i => entry_def h (ug (Number.succ i h)) i,fun n => ?_⟩
  apply down n (n+1) _ (Nat.le_succ n)
  apply (loc _ _ _ (agree (n+1))).mp
  simpa only [length] using (link n).2

end Idempotent_Ultrafilters.Universe.Track
