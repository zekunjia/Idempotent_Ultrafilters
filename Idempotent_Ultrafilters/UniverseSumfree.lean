module

public import Idempotent_Ultrafilters.UniverseFresh
public import Idempotent_Ultrafilters.UniverseSelective

/-!
# The reservoir-generic ultrafilter is not idempotent

A definable orbit inside any reservoir grows by more than a factor of
two at each step. Its range is a sum-free subreservoir, including for
sums with repeated summands. No assumption that the generic family
itself is an element of the ground model is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {G : Set (Reservoir M)}

def SumFree (A : Set ℕ) := ∀ i ∈ A, ∀ j ∈ A, i + j ∉ A

theorem sumFree_def (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ}
    (ha : RealTerm M a) : Definable M fun v => SumFree (a v) := by
  unfold SumFree
  apply allNat h
  let i := (first M k).num h
  apply (FilterTest.digit i ha.weaken).imp
  apply allNat h
  let j := (first M (k+1)).num h
  exact (FilterTest.digit j ha.weaken.weaken).imp
    (FilterTest.digit (plus h i.lift j) ha.weaken.weaken).neg

theorem sumFree_range {s : ℕ → ℕ} (hz : 0 < s 0)
    (hs : ∀ i, s i + s i < s (i+1)) : SumFree (Set.range s) := by
  have ht : StrictMono s := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (hs i)
  have pos (i) : 0 < s i := lt_of_lt_of_le hz (ht.monotone (Nat.zero_le _))
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ⟨n,he⟩
  have hi : i < n := ht.lt_iff_lt.mp (by rw [he]; exact Nat.lt_add_of_pos_right (pos j))
  have hj : j < n := ht.lt_iff_lt.mp (by rw [he]; exact Nat.lt_add_of_pos_left (pos i))
  have e := ht.monotone (show max i j + 1 ≤ n from max_lt hi hj)
  have a := ht.monotone (le_max_left i j)
  have b := ht.monotone (le_max_right i j)
  have c := hs (max i j)
  omega

/-- Construct the thinning by internal numerical recursion. -/
theorem internal_sumFree (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M)
    (hi : A.Infinite) : ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ SumFree B := by
  let P (i j : ℕ) := i + i < j ∧ j ∈ A
  have hp : Diagonal.BinaryTest M P := by
    intro k a b hu hv
    have t : RealTerm M (fun _ : Env k => A) := Term.param ha
    exact (((plus h hu hu).mem hv).congr fun _ _ => nat_mem).and (FilterTest.digit hv t)
  have he (i : ℕ) : ∃ j, P i j := Diagonal.high hi (i+i+1)
  let f := Diagonal.pick he
  have hf (i) : P i (f i) := Diagonal.pick_spec he i
  let F := fun x => nat (f (num x))
  have hm : Endomap M F := by
    intro k t ht
    exact Diagonal.least h hp he (ht.num h)
  let s := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ a => f a)
  have hs (i : ℕ) : s (i+1) = f (s i) := rfl
  have hs' (i : ℕ) : nat (s (i+1)) = F (nat (s i)) := by simp [F,hs]
  have grow (i : ℕ) : s i + s i < s (i+1) := (hf (s i)).1
  have ht : StrictMono s := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (grow i)
  have hy : Number M (fun v : Env 2 => s (num (v 0))) :=
    orbit_term h hm (nat_mem_model h (s 0)) (s := fun j => nat (s j))
      (fun _ => nat_mem_model h _) rfl hs' ((first M 1).num h)
  refine ⟨Set.range s,Diagonal.range_mem h hy,?_,Set.infinite_range_of_injective ht.injective,
    sumFree_range (hf 0).1 grow⟩
  rintro _ ⟨i,rfl⟩
  cases i with
  | zero => exact (hf 0).2
  | succ i => exact (hf (s i)).2

theorem Generic.sumFree (hg : Generic G) (h : TransitiveZF M) :
    ∃ A ∈ genericFamily G, SumFree A := by
  have hd (p : Reservoir M) : ∃ q ≤ p, SumFree q.val := by
    obtain ⟨B,hb,hs,hi,hf⟩ := internal_sumFree h p.mem p.inf
    exact ⟨⟨B,hb,hi⟩,Reservoir.of_subset hs,hf⟩
  obtain ⟨p,hp,e⟩ := hg.hit h SumFree (sumFree_def h ((first M 0).toReal h)) hd
  exact ⟨p.val,⟨p,hp,rfl⟩,e⟩

theorem FreeBase.sum_triple {S U : Mixed.Family} (hu : FreeBase S U)
    (hi : Mixed.IdempotentOn S U) {A : Set ℕ} (ha : A ∈ U) :
    ∃ i ∈ A, ∃ j ∈ A, i + j ∈ A := by
  have ne {X : Set ℕ} (hx : X ∈ U) : X.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun e => hu.empty (e ▸ hx))
  obtain ⟨j,hj,hshift⟩ := ne (hu.inter ha ((hi A (hu.subset ha)).mp ha))
  obtain ⟨i,hj',hs⟩ := ne (hu.inter ha hshift)
  exact ⟨i,hj',j,hj,hs⟩

theorem Generic.not_idempotent (hg : Generic G) (h : TransitiveZF M) :
    ¬ Mixed.IdempotentOn (reals M) (genericFamily G) := by
  intro hi
  obtain ⟨A,ha,hf⟩ := hg.sumFree h
  obtain ⟨i,hi',j,hj,he⟩ := (hg.base h).sum_triple hi ha
  exact hf i hi' j hj he

end Idempotent_Ultrafilters.Universe
