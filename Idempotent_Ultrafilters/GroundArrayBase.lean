module

public import Idempotent_Ultrafilters.UniverseCompress
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.UniverseDiagonal

/-!
# A single binary array for countably many sets of columns

At stage n we make the next interval large enough to hit every unbounded
row with index at most n. We then give the entire interval one binary word,
with each word repeated on arbitrarily late intervals. Least-number search
and iteration keep the construction inside the transitive model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.GroundArray

open ForcingName Bases

variable {M : Set V} {A : ℕ → ℕ → Prop}

private def Step (A : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  a < b ∧ ∀ i ≤ a, (∃ k ≥ a, A i k) → ∃ k ≥ a, k < b ∧ A i k

private theorem step_exists (A : ℕ → ℕ → Prop) (a : ℕ) : ∃ b, Step A a b := by
  have bound (j : ℕ) : ∃ b > a, ∀ i < j, (∃ k ≥ a, A i k) → ∃ k ≥ a, k < b ∧ A i k := by
    induction j with
    | zero => exact ⟨a+1,Nat.lt_succ_self a,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    | succ j ih =>
      obtain ⟨b,hb,hit⟩ := ih
      by_cases e : ∃ k ≥ a, A j k
      · obtain ⟨k,hk,ak⟩ := e
        refine ⟨max b (k+1),hb.trans_le (le_max_left _ _),fun i hi he => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · obtain ⟨l,hl,lt',al⟩ := hit _ lt he
          exact ⟨l,hl,lt'.trans_le (le_max_left _ _),al⟩
        · exact ⟨k,hk,(Nat.lt_succ_self k).trans_le (le_max_right _ _),ak⟩
      · refine ⟨b,hb,fun i hi he => hit i ?_ he⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun ei => e (ei ▸ he))
  obtain ⟨b,hb,hit⟩ := bound (a+1)
  exact ⟨b,hb,fun i hi => hit i (Nat.lt_succ_of_le hi)⟩

private theorem step_def (h : TransitiveZF M) (hd : Diagonal.BinaryTest M A) :
    Diagonal.BinaryTest M (Step A) := by
  intro l a b ha hb
  apply ((ha.mem hb).congr fun _ _ => nat_mem).and
  apply allNat h
  have i := (first M l).num h
  have k := (first M (l+1)).num h
  apply (Diagonal.le i ha.lift).imp
  apply Definable.imp
  · apply exNat h
    exact (Diagonal.le ha.lift.lift k).and (hd i.lift k)
  · apply exNat h
    exact (Diagonal.le ha.lift.lift k).and
      (((k.mem hb.lift.lift).congr fun _ _ => nat_mem).and (hd i.lift k))

private theorem intervals (h : TransitiveZF M) (hd : Diagonal.BinaryTest M A) :
    ∃ s : ℕ → ℕ, Unary M s ∧ StrictMono s ∧ ∀ n, Step A (s n) (s (n+1)) := by
  let f := Diagonal.pick (step_exists A)
  have hf : Unary M f := fun ha => Diagonal.least h (step_def h hd) (step_exists A) ha
  let s := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => f a)
  have hs (n) : Step A (s n) (s (n+1)) := Diagonal.pick_spec (step_exists A) (s n)
  have term : Binary M (fun _ n => s n) :=
    iteration h (s := fun _ => 0) (t := fun _ => f) (fun _ => Term.param (nat_mem_model h 0))
      (fun _ ha => hf ha) (fun _ n => s n) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨s,fun ha => term ha ha,strictMono_nat_of_lt_succ fun n => (hs n).1,hs⟩

private def array (s : ℕ → ℕ) : Set ℕ :=
  {z | ∃ i k, z = cell i k ∧ ∃ n t,
    s (cell n t) ≤ k ∧ k < s (cell n t + 1) ∧ t.testBit i = true}

private theorem array_mem (h : TransitiveZF M) {s : ℕ → ℕ} (hs : Unary M s) :
    array s ∈ reals M := by
  have d : Definable M fun v : Env 1 => num (v 0) ∈ array s := by
    apply exNat h
    apply exNat h
    have i := ((first M 1).num h).lift
    have k := (first M 2).num h
    apply (eqNat ((first M 0).num h).lift.lift (numbered h i k)).and
    apply exNat h
    apply exNat h
    have t := (first M 4).num h
    have j := numbered h ((first M 3).num h).lift t
    exact (Diagonal.le (hs j) k.lift.lift).and
      (((k.lift.lift.mem (hs (Number.succ j h))).congr fun _ _ => nat_mem).and
        (bit_def h t i.lift.lift))
  exact (realAbstraction h (fun _ : Env 0 => fun z => z ∈ array s) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

private theorem array_bit {s : ℕ → ℕ} (hs : StrictMono s) {n t k : ℕ}
    (lo : s (cell n t) ≤ k) (hi : k < s (cell n t + 1)) (i : ℕ) :
    cell i k ∈ array s ↔ t.testBit i = true := by
  constructor
  · rintro ⟨i',k',e,n',t',lo',hi',hb⟩
    obtain ⟨rfl,rfl⟩ := cell_injective e
    have l := hs.lt_iff_lt.mp (lo.trans_lt hi')
    have r := hs.lt_iff_lt.mp (lo'.trans_lt hi)
    have et := (cell_injective (show cell n t = cell n' t' by omega)).2
    exact et.symm ▸ hb
  · exact fun hb => ⟨i,k,rfl,n,t,lo,hi,hb⟩

/-- Every binary word, including its trailing zeros, occurs arbitrarily
far out on every unbounded row of a definable table. -/
theorem columns (h : TransitiveZF M) (hd : Diagonal.BinaryTest M A) :
    ∃ y ∈ reals M, ∀ j, (∀ a, ∃ k ≥ a, A j k) → ∀ (t N : ℕ),
      ∃ k > N, A j k ∧ ∀ i, cell i k ∈ y ↔ t.testBit i = true := by
  obtain ⟨s,hs,hm,ht⟩ := intervals h hd
  refine ⟨array s,array_mem h hs,fun j hj t N => ?_⟩
  let n := max j (N+1)
  have le : n ≤ s (cell n t) :=
    (Nat.le_add_left n _).trans (hm.id_le (cell n t))
  obtain ⟨k,lo,hi,ak⟩ := (ht (cell n t)).2 j ((le_max_left _ _).trans le) (hj _)
  exact ⟨k,(le_max_right _ _).trans (le.trans lo),ak,array_bit hm lo hi⟩

end Idempotent_Ultrafilters.Universe.GroundArray
