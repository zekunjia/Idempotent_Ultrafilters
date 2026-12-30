module

public import Idempotent_Ultrafilters.AlmostOrder
public import Idempotent_Ultrafilters.PureBarrier
public import Idempotent_Ultrafilters.UniverseBand
public import Idempotent_Ultrafilters.UniverseCompress
public import Mathlib.Data.Nat.Nth

/-! # Coding a real by a thinning of an infinite subset of the natural numbers

The bits of the rank within the original set successively split it into
alternating halves. At depth n we take the unique rank with the prescribed
first n bits and a final marker at position n. Thus each fixed digit on the
diagonal eventually has its prescribed value. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FilterCoding

open ForcingName Set
open scoped Classical

noncomputable section

variable {M : Set V} {X r : Set ℕ} {p : Mixed.Family} {k : ℕ}

def Marked (r : Set ℕ) (n j : ℕ) := ∀ i, j.testBit i = true ↔ i = n ∨ i < n ∧ i ∈ r

def digit (X : Set ℕ) (i : ℕ) := {m ∈ X | (BandCount.count X m).testBit i = true}

def Y (X r : Set ℕ) := {m ∈ X | ∃ n, Marked r n (BandCount.count X m)}

def decode (X : Set ℕ) (p : Mixed.Family) := {i | digit X i ∈ p}

theorem Y_subset (X r : Set ℕ) : Y X r ⊆ X := fun _ a => a.1

private theorem rank_eq (X : Set ℕ) (m : ℕ) :
    BandCount.count X m = Nat.count (fun t => t ∈ X) m := by
  induction m with
  | zero => exact BandCount.zero _
  | succ n ih =>
    rw [Nat.count_succ,← ih]
    by_cases h : n ∈ X
    · exact (BandCount.succ_yes h).trans (by simp [h])
    · exact (BandCount.succ_no h).trans (by simp [h])

def word (r : Set ℕ) (n : ℕ) :=
  ∑ i ∈ insert n ((Finset.range n).filter (fun i => i ∈ r)), 2 ^ i

theorem word_bits (r : Set ℕ) (n : ℕ) : Marked r n (word r n) := by
  intro i
  rw [word,← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow]
  simp

theorem marked_iff (r : Set ℕ) (n j : ℕ) : Marked r n j ↔ j = word r n := by
  constructor
  · intro a
    exact Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((a i).trans (word_bits r n i).symm)
  · rintro rfl
    exact word_bits _ _

theorem word_inj (r : Set ℕ) : Function.Injective (word r) := by
  have le (i j : ℕ) (e : word r i = word r j) : i ≤ j := by
    have b := (word_bits r i i).mpr (Or.inl rfl)
    rw [e] at b
    exact ((word_bits r j i).mp b).elim le_of_eq fun a => a.1.le
  exact fun i j e => le_antisymm (le i j e) (le j i e.symm)

def point (X r : Set ℕ) (n : ℕ) := Nat.nth (fun t => t ∈ X) (word r n)

theorem point_mem (hx : X.Infinite) (r : Set ℕ) (n : ℕ) :
    point X r n ∈ Y X r := by
  have hi : (Set.ofPred (fun t => t ∈ X)).Infinite := hx
  refine ⟨Nat.nth_mem_of_infinite hi _,n,(marked_iff _ _ _).mpr ?_⟩
  rw [rank_eq]
  exact Nat.count_nth_of_infinite hi _

theorem Y_infinite (hx : X.Infinite) (r : Set ℕ) : (Y X r).Infinite := by
  have hi : (Set.ofPred (fun t => t ∈ X)).Infinite := hx
  have e : Function.Injective (point X r) := (Nat.nth_injective hi).comp (word_inj r)
  exact (infinite_range_of_injective e).mono (range_subset_iff.mpr (point_mem hx r))

theorem finite_errors (X r : Set ℕ) (i : ℕ) :
    {m ∈ Y X r | ¬ (m ∈ digit X i ↔ i ∈ r)}.Finite := by
  apply ((finite_Iic i).image (point X r)).subset
  rintro m ⟨⟨hm,n,d⟩,e⟩
  have a : n ≤ i := by
    by_contra! b
    apply e
    simp [digit,hm,d i,b,b.ne]
  refine ⟨n,a,?_⟩
  rw [point,← (marked_iff _ _ _).mp d,rank_eq]
  exact Nat.nth_count hm

theorem decode_eq_of {S : Mixed.Family} (hf : Mixed.FreeOn S p)
    (hd : ∀ i, digit X i ∈ S) (hi : ∀ A ∈ p, A.Infinite) (hy : Y X r ∈ p) :
    decode X p = r := by
  ext i
  change digit X i ∈ p ↔ i ∈ r
  constructor
  · intro b
    by_contra e
    apply hi _ (hf.inter hy b)
    exact (finite_errors X r i).subset fun _ a => ⟨a.1,fun z => e (z.mp a.2)⟩
  · intro e
    apply (hf.either _ (hd i)).resolve_right
    intro b
    apply hi _ (hf.inter hy b)
    exact (finite_errors X r i).subset fun _ a => ⟨a.1,fun z => a.2 (z.mpr e)⟩

variable {a b : Env k → Set ℕ} {n j : Env k → ℕ} {P : Env k → Mixed.Family}

theorem marked_def (h : TransitiveZF M) (hb : RealTerm M b) (hn : Number M n)
    (hj : Number M j) : Definable M (fun v => Marked (b v) (n v) (j v)) := by
  unfold Marked
  apply allNat h
  have i := (first M k).num h
  exact (bit_def h hj.lift i).iff (((i.eq hn.lift).congr fun _ _ => nat_inj.eq_iff).or
    (((i.mem hn.lift).congr fun _ _ => nat_mem).and (FilterTest.digit i hb.weaken)))

theorem digit_term (h : TransitiveZF M) (ha : RealTerm M a) (hn : Number M n) :
    RealTerm M (fun v => digit (a v) (n v)) := by
  unfold digit
  apply realAbstraction h
  have m := (first M k).num h
  exact (FilterTest.digit m ha.weaken).and (bit_def h (count_below h ha.weaken m) hn.lift)

theorem Y_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => Y (a v) (b v)) := by
  unfold Y
  apply realAbstraction h
  have m := (first M k).num h
  apply (FilterTest.digit m ha.weaken).and
  apply exNat h
  exact marked_def h hb.weaken.weaken ((first M (k+1)).num h)
    (count_below h ha.weaken m).lift

theorem decode_members_term (h : TransitiveZF M) (ha : RealTerm M a)
    {z : Env k → V} (hz : Term M z) :
    RealTerm M (fun v => decode (a v) (FilterTest.members (z v))) :=
  realAbstraction h (fun v i => real (digit (a v) i) ∈ z v)
    ((digit_term h ha.weaken ((first M k).num h)).mem hz.weaken)

theorem decode_term (h : TransitiveZF M) (ha : RealTerm M a)
    (hp : Term M (fun v => family (P v))) : RealTerm M (fun v => decode (a v) (P v)) := by
  unfold decode
  apply realAbstraction h
  exact ((digit_term h ha.weaken ((first M k).num h)).mem hp.weaken).congr fun _ _ => mem_family

theorem Y_mem (h : TransitiveZF M) (hx : X ∈ reals M) (hr : r ∈ reals M) : Y X r ∈ reals M :=
  (Y_term h (a := fun _ : Env 0 => X) (b := fun _ => r)
    (Term.param hx) (Term.param hr)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem digit_mem (h : TransitiveZF M) (hx : X ∈ reals M) (i : ℕ) : digit X i ∈ reals M :=
  (digit_term h (a := fun _ : Env 0 => X) (n := fun _ => i)
    (Term.param hx) (Term.param (nat_mem_model h i))).closed Fin.elim0 (fun j => Fin.elim0 j)

theorem decode_mem (h : TransitiveZF M) (hx : X ∈ reals M) (hp : family p ∈ M) :
    decode X p ∈ reals M :=
  (decode_term h (a := fun _ : Env 0 => X) (P := fun _ => p)
    (Term.param hx) (Term.param hp)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem decode_eq (h : TransitiveZF M) (hx : X ∈ reals M)
    (hf : Mixed.FreeOn (reals M) p) (hy : Y X r ∈ p) : decode X p = r := by
  exact decode_eq_of hf (digit_mem h hx) (fun _ e => Pure.large_infinite h hf e) hy

theorem decode_ultrafilter {U : Ultrafilter ℕ} (hf : Free U) (hy : Y X r ∈ U) :
    decode X (Mixed.members U) = r :=
  decode_eq_of (Mixed.freeOn_members.mpr hf) (fun _ => Set.mem_univ _)
    (fun _ e => Forcing.infinite_mem hf e) hy

end

end Idempotent_Ultrafilters.Universe.FilterCoding
