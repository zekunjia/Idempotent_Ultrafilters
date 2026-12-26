module

public import Idempotent_Ultrafilters.UniverseSequence
public import Idempotent_Ultrafilters.UniverseBase

/-!
# Internal diagonalization and splitting of infinite sets

The diagonal chooses the first sufficiently large point in each finite
intersection. Splitting uses alternate points of a strictly increasing
orbit. In both cases the relevant range is constructed by definable
separation, rather than treating an externally chosen real as internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open scoped Classical

variable {M : Set V} {k : ℕ}

namespace Diagonal

theorem high {A : Set ℕ} (hi : A.Infinite) (n : ℕ) : ∃ m, n ≤ m ∧ m ∈ A := by
  obtain ⟨m,hm,hn⟩ := hi.exists_notMem_finite (Set.finite_range (fun i : Fin n => i.val))
  exact ⟨m,le_of_not_gt fun he => hn ⟨⟨m,he⟩,rfl⟩,hm⟩

theorem le {a b : Env k → ℕ} (ha : Number M a) (hb : Number M b) :
    Definable M (fun v => a v ≤ b v) :=
  (hb.mem ha).neg.congr fun _ _ => by simp

def BinaryTest (M : Set V) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {k : ℕ} {a b : Env k → ℕ}, Number M a → Number M b →
    Definable M (fun v => P (a v) (b v))

variable {P : ℕ → ℕ → Prop}

noncomputable def pick (he : ∀ i, ∃ m, P i m) (i : ℕ) := Nat.find (he i)

theorem pick_spec (he : ∀ i, ∃ m, P i m) (i : ℕ) : P i (pick he i) :=
  Nat.find_spec (he i)

/-- Uniform least-number search with a definable numerical test. -/
theorem least (h : TransitiveZF M) (hp : BinaryTest M P) (he : ∀ i, ∃ m, P i m)
    {a : Env k → ℕ} (ha : Number M a) : Number M (fun v => pick he (a v)) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have y := (first M k).num h
  have d : Definable M (fun v : Env (k+1) =>
      P (a (drop v)) (num (v 0)) ∧ ∀ n < num (v 0), ¬ P (a (drop v)) n) := by
    apply (hp ha.lift y).and
    apply allNat h
    let n := (first M (k+1)).num h
    exact ((n.mem y.lift).congr fun _ _ => nat_mem).imp (hp ha.lift.lift n).neg
  apply (((first M k).mem (Term.param h.infinity)).and d).congr
  intro v _
  change v 0 ∈ ZFSet.omega ∧ _ ↔ v 0 = nat (Nat.find (he (a (drop v))))
  rw [← Nat.find_eq_iff (he (a (drop v)))]
  constructor
  · rintro ⟨hm,heq⟩
    rw [heq,nat_num hm]
  · intro e
    rw [e,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

theorem range_mem (h : TransitiveZF M) {f : ℕ → ℕ}
    (hf : Number M (fun v : Env 2 => f (num (v 0)))) :
    Set.range f ∈ reals M := by
  have hd : Definable M (fun v : Env 1 => ∃ i : ℕ, f i = num (v 0)) := by
    apply exNat h
    exact (hf.eq ((first M 0).num h).lift).congr fun _ _ => nat_inj.eq_iff
  have g := realAbstraction h (fun _ : Env 0 => fun m => m ∈ Set.range f) hd
  exact g.closed Fin.elim0 (fun i => Fin.elim0 i)

theorem functional (s : ℕ → V) : Functional (omegaGraph s) := by
  intro x y z hy hz
  obtain ⟨i,hi⟩ := mem_omegaGraph.mp hy
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hi
  exact (pair_mem_omegaGraph.mp hz)

theorem term (h : TransitiveZF M) {s : ℕ → V} (hs : omegaGraph s ∈ M)
    {a : Env k → ℕ} (ha : Number M a) : Term M (fun v => s (a v)) := by
  have he (n : ℕ) : applyGraph (omegaGraph s) (nat n) = s n :=
    (functional s).apply_eq (pair_mem_omegaGraph.mpr rfl)
  simpa only [he] using (Term.param hs).app ha h (fun _ _ => functional _)

end Diagonal

/-- A pseudointersection of a coded decreasing-modulo-finite sequence. -/
theorem diagonal (h : TransitiveZF M) {s : ℕ → Set ℕ}
    (hs : omegaGraph (fun i => real (s i)) ∈ M) (hi : ∀ n, (s n).Infinite)
    (hd : ∀ n, (s (n+1) \ s n).Finite) :
    ∃ B ∈ reals M, B.Infinite ∧ ∀ i, (B \ s i).Finite := by
  let P (i m : ℕ) := i ≤ m ∧ ∀ j ≤ i, m ∈ s j
  have hp : Diagonal.BinaryTest M P := by
    intro k a b ha hb
    apply (Diagonal.le ha hb).and
    apply allNat h
    have j := (first M k).num h
    have t : RealTerm M fun v : Env (k+1) => s (num (v 0)) := Diagonal.term h hs j
    exact (Diagonal.le j ha.lift).imp (FilterTest.digit hb.lift t)
  have bound (i : ℕ) : ∃ k : ℕ, ∀ m > k, m ∈ s i → ∀ j ≤ i, m ∈ s j := by
    induction i with
    | zero =>
      refine ⟨0,fun m _ hm j hj => ?_⟩
      rwa [Nat.eq_zero_of_le_zero hj]
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := (hd i).bddAbove
      refine ⟨max k l,?_⟩
      intro m hgt hm j hj
      rcases Nat.lt_or_eq_of_le hj with e | rfl
      · have hi' : m ∈ s i := by
          by_contra he
          exact (not_le_of_gt (max_lt_iff.mp hgt).2) (hl (show m ∈ s (i+1) \ s i from ⟨hm,he⟩))
        exact hk _ (max_lt_iff.mp hgt).1 hi' _ (Nat.le_of_lt_succ e)
      · exact hm
  have he (i : ℕ) : ∃ m, P i m := by
    obtain ⟨k,hk⟩ := bound i
    obtain ⟨m,hge,hm⟩ := Diagonal.high (hi i) (max i (k+1))
    exact ⟨m,(max_le_iff.mp hge).1,hk m (max_le_iff.mp hge).2 hm⟩
  let f := Diagonal.pick he
  have hf (i) : P i (f i) := Diagonal.pick_spec he i
  refine ⟨Set.range f,Diagonal.range_mem h (Diagonal.least h hp he ((first M 1).num h)),?_,?_⟩
  · exact Set.infinite_of_forall_exists_gt fun i =>
      ⟨f (i+1),Set.mem_range_self _,(hf (i+1)).1⟩
  · intro i
    apply (Set.finite_range (fun j : Fin i => f j.val)).subset
    rintro m ⟨⟨j,rfl⟩,hn⟩
    exact ⟨⟨j,lt_of_not_ge fun hji => hn ((hf j).2 i hji)⟩,rfl⟩

/-- Alternate terms of a strictly increasing internal orbit split the set.
The orbit need not enumerate every point of A. -/
theorem internal_split (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M)
    (hi : A.Infinite) : ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ (A \ B).Infinite := by
  let P (i j : ℕ) := i < j ∧ j ∈ A
  have hp : Diagonal.BinaryTest M P := by
    intro k a b ha' hb
    have t : RealTerm M (fun _ : Env k => A) := Term.param ha
    exact ((ha'.mem hb).congr fun _ _ => nat_mem).and (FilterTest.digit hb t)
  have he (i : ℕ) : ∃ j, P i j := Diagonal.high hi (i+1)
  let f := Diagonal.pick he
  have hf (i) : P i (f i) := Diagonal.pick_spec he i
  let F := fun x => nat (f (num x))
  have hm : Endomap M F := by
    intro k t ht
    exact Diagonal.least h hp he (ht.num h)
  let s := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ a => f a)
  have hs (i : ℕ) : s (i+1) = f (s i) := rfl
  have hs' (i : ℕ) : nat (s (i+1)) = F (nat (s i)) := by simp [F,hs]
  have ht : StrictMono s := strictMono_nat_of_lt_succ fun i => (hf (s i)).1
  have hx (i : ℕ) : s i ∈ A := by
    cases i with
    | zero => exact (hf 0).2
    | succ i => exact (hf (s i)).2
  let even := fun i => s (i+i)
  let odd := fun i => s (i+i+1)
  have hy : Number M (fun v : Env 2 => even (num (v 0))) := by
    let i := (first M 1).num h
    exact orbit_term h hm (nat_mem_model h (s 0)) (s := fun j => nat (s j))
      (fun _ => nat_mem_model h _) rfl hs' (plus h i i)
  refine ⟨Set.range even,Diagonal.range_mem h hy,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hx _
  · apply Set.infinite_range_of_injective
    intro i j e
    have heq := ht.injective (show s (i+i) = s (j+j) from e)
    omega
  · have hodd : Function.Injective odd := by
      intro i j e
      have heq : i+i+1 = j+j+1 := ht.injective e
      omega
    apply (Set.infinite_range_of_injective hodd).mono
    rintro _ ⟨i,rfl⟩
    refine ⟨hx (i+i+1),?_⟩
    rintro ⟨j,hj⟩
    have heq : j+j = i+i+1 := ht.injective hj
    omega

end Idempotent_Ultrafilters.Universe
