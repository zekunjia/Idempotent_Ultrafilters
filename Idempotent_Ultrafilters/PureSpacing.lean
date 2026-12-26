module

public import Idempotent_Ultrafilters.UniverseSelective
public import Idempotent_Ultrafilters.UniverseMarginals
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# Spacing members of a selective family

Given an internal numerical map which is injective on a member, the
indices and values can be separated in the increasing direction.
An internal sequence of cutoffs bounds all small values. An injective
choice of interval labels followed by a parity choice skips alternate
intervals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set
open scoped Classical

variable {M : Set V} {w : Mixed.Family} {f : ℕ → ℕ} {A : Set ℕ}

theorem unbounded (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) w)
    (ha : A ∈ w) (k : ℕ) : ∃ j ∈ A, k ≤ j := by
  obtain ⟨C,hc,he⟩ := free_avoid hu (fun i => {i}) k
    (fun i _ => Two.finite_real h (finite_singleton i)) (fun i _ => hu.free i)
  obtain ⟨j,hj,hj'⟩ := free_disjoint hu ha hc
  exact ⟨j,hj,le_of_not_gt fun e => he j hj' j e rfl⟩

private theorem cutoffs (h : TransitiveZF M) (hf : Unary M f) (ha : A ∈ reals M)
    (hinj : InjOn f A) :
    ∃ b : ℕ → ℕ, Unary M b ∧ StrictMono b ∧ ∀ i j, j ∈ A → b (i+1) ≤ j → b i < f j := by
  let P (i k : ℕ) := i < k ∧ ∀ j ∈ A, k ≤ j → i < f j
  have ht : Diagonal.BinaryTest M P := by
    intro n i k hi hk
    apply ((hi.mem hk).congr fun _ _ => nat_mem).and
    apply allNat h
    have j := (first M n).num h
    have a : RealTerm M (fun _ : Env (n+1) => A) := Term.param ha
    exact (FilterTest.digit j a).imp ((Diagonal.le hk.lift j).imp
      ((hi.lift.mem (hf j)).congr fun _ _ => nat_mem))
  have he (i : ℕ) : ∃ k, P i k := by
    have fin : {j ∈ A | f j ≤ i}.Finite := Finite.of_injOn
      (show MapsTo f {j ∈ A | f j ≤ i} (Iic i) from fun _ hj => hj.2)
      (hinj.mono fun _ hj => hj.1) (finite_Iic i)
    obtain ⟨m,hm⟩ := fin.bddAbove
    refine ⟨max i m + 1, Nat.lt_succ_of_le (le_max_left _ _), fun j hj hj' => ?_⟩
    exact lt_of_not_ge fun e => Nat.not_succ_le_self _ (hj'.trans
      ((hm (show j ∈ {j ∈ A | f j ≤ i} from ⟨hj,e⟩)).trans (le_max_right _ _)))
  let b := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => Diagonal.pick he x)
  have hs (n : ℕ) : P (b n) (b (n+1)) := Diagonal.pick_spec he (b n)
  refine ⟨b,?_,strictMono_nat_of_lt_succ fun n => (hs n).1,fun n => (hs n).2⟩
  have hc : Binary M (fun _ => b) := iteration (s := fun _ => 0) (t := fun _ => Diagonal.pick he) h
    (fun _ => Term.param (nat_mem_model h 0)) (fun _ hj => Diagonal.least h ht he hj)
    (fun _ => b) (fun _ => rfl) (fun _ _ => rfl)
  intro _ _ hi
  exact hc hi hi

private theorem separated_labels (h : TransitiveZF M) (hs : SelectiveOn M w)
    {b : ℕ → ℕ} (hb : Unary M b) (hm : StrictMono b) :
    ∃ C ∈ w, ∀ i ∈ C, ∀ j ∈ C, i < j → ∃ k, i < b k ∧ b (k+1) ≤ j := by
  let P (i k : ℕ) := i < b k
  have ht : Diagonal.BinaryTest M P := fun hi hk =>
    (hi.mem (hb hk)).congr fun _ _ => nat_mem
  have he (i : ℕ) : ∃ k, P i k := ⟨i+1,lt_of_lt_of_le (Nat.lt_succ_self i) (hm.id_le _)⟩
  let d := Diagonal.pick he
  have hd : Unary M d := fun hi => Diagonal.least h ht he hi
  have hd' (i : ℕ) : i < b (d i) := Diagonal.pick_spec he i
  obtain ⟨C,hc,hc'⟩ := hs.2 d (Unary.graph_mem hd h)
  rcases hc' with ⟨n,hn⟩ | hinj
  · obtain ⟨i,hi,hge⟩ := unbounded h hs.1 hc (b n)
    exact (not_lt.mpr hge (by simpa only [hn i hi] using hd' i)).elim
  have hpar : {n | 2 ∣ d n} ∈ reals M := by
    have t : Number M (fun _ : Env 1 => 2) := Term.param (nat_mem_model h 2)
    exact (realAbstraction h (fun _ : Env 0 => fun i => 2 ∣ d i)
      (divides_def h t (hd ((first M 0).num h)))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have even : ∃ E ∈ w, ∀ i ∈ E, ∀ j ∈ E, (2 ∣ d i ↔ 2 ∣ d j) := by
    rcases hs.1.either _ hpar with hE | hE
    · exact ⟨_,hE,fun _ hi _ hj => ⟨fun _ => hj,fun _ => hi⟩⟩
    · exact ⟨_,hE,fun _ hi _ hj => ⟨fun e => (hi e).elim,fun e => (hj e).elim⟩⟩
  obtain ⟨E,hE,par⟩ := even
  refine ⟨_,hs.1.inter hc hE,?_⟩
  rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
  have e : d i ≤ d j := @Nat.find_min' (P i) (fun _ => Classical.propDecidable _) (he i)
    (d j) (show P i (d j) from hij.trans (hd' j))
  have ne : d i ≠ d j := fun eq => hij.ne (hinj hi hj eq)
  have ep := par i hi' j hj'
  have lt : d i + 1 < d j := by omega
  exact ⟨d i,hd' i,le_of_not_gt (@Nat.find_min (P j) (fun _ => Classical.propDecidable _)
    (he j) (d i + 1) lt)⟩

theorem spacing (h : TransitiveZF M) (hs : SelectiveOn M w) (hf : Unary M f)
    (ha : A ∈ w) (hi : InjOn f A) :
    ∃ C ∈ w, ∀ i ∈ C, ∀ j ∈ C, i < j → i < f j := by
  obtain ⟨b,hb,hm,hstep⟩ := cutoffs h hf (hs.1.subset ha) hi
  obtain ⟨D,hd,sep⟩ := separated_labels h hs hb hm
  refine ⟨_,hs.1.inter ha hd,?_⟩
  rintro i ⟨_,hi'⟩ j ⟨hj,hj'⟩ hij
  obtain ⟨k,hki,hkj⟩ := sep i hi' j hj' hij
  exact hki.trans (hstep k j hj hkj)

end Idempotent_Ultrafilters.Universe.Pure
