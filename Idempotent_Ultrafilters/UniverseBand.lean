module

public import Idempotent_Ultrafilters.RawReduction
public import Idempotent_Ultrafilters.TwoInputs

/-!
# Internal counting and finite-neighborhood images

A finite computation record gives the count of a set below a cutoff. The
cutoff and the set may vary with the parameters of the defining formula.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {k : ℕ}

namespace BandCount

noncomputable def count (A : Set ℕ) (i : ℕ) := (A ∩ Iio i).ncard

theorem zero (A : Set ℕ) : count A 0 = 0 := by
  have e : A ∩ Iio 0 = ∅ := by ext; simp
  rw [count,e,ncard_empty]

theorem succ_yes {A : Set ℕ} {i : ℕ} (hi : i ∈ A) : count A (i+1) = count A i + 1 := by
  have e : A ∩ Iio (i+1) = insert i (A ∩ Iio i) := by
    ext j
    simp only [mem_inter_iff,mem_Iio,mem_insert_iff,Nat.lt_succ_iff,le_iff_lt_or_eq]
    grind
  unfold count
  rw [e,ncard_insert_of_notMem (by simp : i ∉ A ∩ Iio i) ((finite_Iio _).subset inter_subset_right)]

theorem succ_no {A : Set ℕ} {i : ℕ} (hi : i ∉ A) : count A (i+1) = count A i := by
  have e : A ∩ Iio (i+1) = A ∩ Iio i := by
    ext j
    simp only [mem_inter_iff,mem_Iio,Nat.lt_succ_iff,le_iff_lt_or_eq]
    grind
  unfold count
  rw [e]

def Record (A : Set ℕ) (n r : ℕ) (t : V) :=
  seen t 0 0 ∧ ∀ i j, seen t i j → (i = n → j = r) ∧
    (i < n → (i ∈ A → seen t (i+1) (j+1)) ∧ (i ∉ A → seen t (i+1) j))

theorem record_iff (h : TransitiveZF M) (A : Set ℕ) (n r : ℕ) :
    (∃ t ∈ M, Record A n r t) ↔ count A n = r := by
  constructor
  · rintro ⟨t,_,hz,ht⟩
    have aux (i : ℕ) (hi : i ≤ n) : seen t i (count A i) := by
      induction i with
      | zero => rwa [zero]
      | succ i ih =>
        have e := (ht _ _ (ih (Nat.le_of_succ_le hi))).2 hi
        by_cases hA : i ∈ A
        · rw [succ_yes hA]
          exact e.1 hA
        · rw [succ_no hA]
          exact e.2 hA
    exact (ht _ _ (aux _ le_rfl)).1 rfl
  · rintro rfl
    obtain ⟨t,ht,he⟩ := record_exists h (count A) n
    refine ⟨t,ht,(he _ _).mpr ⟨Nat.zero_le _,(zero _).symm⟩,fun i j hij => ?_⟩
    obtain ⟨_,rfl⟩ := (he i j).mp hij
    exact ⟨fun e => congrArg (count A) e,fun hi =>
      ⟨fun hA => (he _ _).mpr ⟨hi,(succ_yes hA).symm⟩,
       fun hA => (he _ _).mpr ⟨hi,(succ_no hA).symm⟩⟩⟩

theorem record_def (h : TransitiveZF M) {a : Env k → Set ℕ} {n r : Env k → ℕ}
    {t : Env k → V} (ha : RealTerm M a) (hn : Number M n) (hr : Number M r)
    (ht : Term M t) : Definable M (fun v => Record (a v) (n v) (r v) (t v)) := by
  unfold Record
  have hz : Number M (fun _ : Env k => 0) := Term.param (nat_mem_model h 0)
  apply (Number.seen hz hz ht h).and
  apply allNat h
  apply allNat h
  have hi := ((first M k).num h).lift
  have hj := (first M (k+1)).num h
  apply (Number.seen hi hj ht.weaken.weaken h).imp
  have eq (f g : Env (k+2) → ℕ) (hf : Number M f) (hg : Number M g) :
      Definable M fun v => f v = g v := (hf.eq hg).congr fun _ _ => nat_inj.eq_iff
  have lt := (hi.mem hn.lift.lift).congr
    (Q := fun v => num (drop v 0) < n (drop (drop v))) fun _ _ => nat_mem
  have d := FilterTest.digit hi ha.weaken.weaken
  apply ((eq _ _ hi hn.lift.lift).imp (eq _ _ hj hr.lift.lift)).and
  exact lt.imp ((d.imp (Number.seen (Number.succ hi h) (Number.succ hj h) ht.weaken.weaken h)).and
    (d.neg.imp (Number.seen (Number.succ hi h) hj ht.weaken.weaken h)))

end BandCount

theorem count_below (h : TransitiveZF M) {a : Env k → Set ℕ} {n : Env k → ℕ}
    (ha : RealTerm M a) (hn : Number M n) :
    Number M (fun v => (a v ∩ Set.Iio (n v)).ncard) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have z := first M k
  have hg := BandCount.record_def h ha.weaken.weaken hn.lift.lift (z.num h).lift (first M (k+1))
  apply ((z.mem (Term.param h.infinity)).and hg.ex).congr
  intro w _
  simp only [drop_cons,Fin.cons_zero]
  rw [BandCount.record_iff h]
  constructor
  · rintro ⟨hw,he⟩
    exact (nat_num hw).symm.trans (congrArg nat he.symm)
  · intro he
    change w 0 = nat (BandCount.count (a (drop w)) (n (drop w))) at he
    rw [he,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

theorem band_def (h : TransitiveZF M) {a : Env k → Set ℕ} {i j : Env k → ℕ}
    (ha : RealTerm M a) (hi : Number M i) (hj : Number M j) :
    Definable M fun v => Words.band (a v) (i v) (j v) := by
  have left := (Diagonal.le hi hj).and (Diagonal.le (count_below h ha hj) hi)
  have right := (Diagonal.le hj hi).and (Diagonal.le (count_below h ha hi) hj)
  apply (left.or right).congr
  intro v _
  unfold Words.band
  constructor
  · rintro (⟨e,d⟩|⟨e,d⟩)
    · rwa [max_eq_right e,min_eq_left e]
    · rwa [max_eq_left e,min_eq_right e]
  · intro d
    rcases le_total (i v) (j v) with e | e
    · rw [max_eq_right e,min_eq_left e] at d
      exact Or.inl ⟨e,d⟩
    · rw [max_eq_left e,min_eq_right e] at d
      exact Or.inr ⟨e,d⟩

theorem reach_term (h : TransitiveZF M) {a b : Env k → Set ℕ} (ha : RealTerm M a)
    (hb : RealTerm M b) : RealTerm M fun v => Words.reach (Words.band (a v)) (b v) := by
  apply realAbstraction h (fun v j => ∃ i ∈ b v, Words.band (a v) i j)
  apply exNat h
  have i := (first M (k+1)).num h
  have j := ((first M k).num h).lift
  exact (FilterTest.digit i hb.weaken.weaken).and (band_def h ha.weaken.weaken i j)

end Idempotent_Ultrafilters.Universe
