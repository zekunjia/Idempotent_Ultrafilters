module

public import Idempotent_Ultrafilters.RelTests
public import Idempotent_Ultrafilters.UniverseCompress

/-!
# A universal open evaluator on the reals of a transitive domain

An input marks cylinders indexed by an output coordinate, a prefix
length and a binary word. The evaluator reads these marks on the input
itself. Both the evaluator and its finite approximations are internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set Bases

variable {M : Set V} {x : Set ℕ} {k : ℕ} {a : Env k → Set ℕ}
    {i j n t : Env k → ℕ} {f : ℕ → Mixed.Family}

def matchesBits (x : Set ℕ) (n t : ℕ) : Prop :=
  ∀ i < n, i ∈ x ↔ t.testBit i = true

private theorem matches_def (h : TransitiveZF M) (ha : RealTerm M a)
    (hn : Number M n) (ht : Number M t) :
    Definable M (fun v => matchesBits (a v) (n v) (t v)) := by
  unfold matchesBits
  apply allNat h
  have u := (first M k).num h
  exact ((u.mem hn.lift).congr fun _ _ => nat_mem).imp
    ((FilterTest.digit u ha.weaken).iff (bit_def h ht.lift u))

private theorem pattern_exists (x : Set ℕ) (n : ℕ) : ∃ t, matchesBits x n t := by
  have hf : (x ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
  refine ⟨∑ j ∈ hf.toFinset, 2 ^ j,fun i hi => ?_⟩
  rw [← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow,
    Set.Finite.mem_toFinset]
  exact ⟨fun he => ⟨he,hi⟩,fun he => he.1⟩

noncomputable def universal (x : Set ℕ) : Set ℕ :=
  {j | ∃ n t, matchesBits x n t ∧ cell j (cell n t) ∈ x}

def stage (i : ℕ) (x : Set ℕ) : Set ℕ :=
  {j | ∃ n < i, ∃ t < i, matchesBits x n t ∧ cell j (cell n t) ∈ x}

theorem universal_term (h : TransitiveZF M) (ha : RealTerm M a) :
    RealTerm M (fun v => universal (a v)) := by
  unfold universal
  apply realAbstraction h
  apply exNat h
  apply exNat h
  have z := ha.weaken.weaken.weaken
  have y := ((first M k).num h).lift.lift
  have u := ((first M (k+1)).num h).lift
  have w := (first M (k+2)).num h
  exact (matches_def h z u w).and (FilterTest.digit (numbered h y (numbered h u w)) z)

theorem universal_mem (h : TransitiveZF M) (hx : x ∈ reals M) : universal x ∈ reals M :=
  (universal_term (a := fun _ : Env 0 => x) h (Term.param hx)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem stage_term (h : TransitiveZF M) (hi : Number M i) (ha : RealTerm M a) :
    RealTerm M (fun v => stage (i v) (a v)) := by
  unfold stage
  apply realAbstraction h
  apply exNat h
  have u := (first M (k+1)).num h
  apply ((u.mem hi.lift.lift).congr fun _ _ => nat_mem).and
  apply exNat h
  have z := ha.weaken.weaken.weaken
  have y := ((first M k).num h).lift.lift
  have w := (first M (k+2)).num h
  exact ((w.mem hi.lift.lift.lift).congr fun _ _ => nat_mem).and
    ((matches_def h z u.lift w).and (FilterTest.digit (numbered h y (numbered h u.lift w)) z))

theorem stage_mem (h : TransitiveZF M) (i : ℕ) (hx : x ∈ reals M) : stage i x ∈ reals M :=
  (stage_term (i := fun _ : Env 0 => i) (a := fun _ => x)
    h (Term.param (nat_mem_model h i)) (Term.param hx)).closed Fin.elim0 (fun j => Fin.elim0 j)

private theorem cell_mono {i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    cell i j ≤ cell k l :=
  Nat.add_le_add (Nat.mul_self_le_mul_self (Nat.add_le_add hi hj)) hi

theorem stage_prefix (i k : ℕ) : ∃ l : ℕ, ∀ x y : Set ℕ,
    (∀ j < l, j ∈ x ↔ j ∈ y) → ∀ j < k, j ∈ stage i x ↔ j ∈ stage i y := by
  let l := max i (cell k (cell i i) + 1)
  refine ⟨l,fun x y h j hj => ?_⟩
  simp only [stage,mem_ofPred_eq]
  refine exists_congr fun n => and_congr_right fun hn =>
    exists_congr fun t => and_congr_right fun ht => and_congr ?_ ?_
  · refine forall_congr' fun s => forall_congr' fun hs => iff_congr (h s ?_) Iff.rfl
    exact lt_of_lt_of_le (lt_trans hs hn) (le_max_left _ _)
  · apply h
    have hm := cell_mono hj.le (cell_mono hn.le ht.le)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hm) (le_max_right _ _)

theorem stage_eventually (x : Set ℕ) (k : ℕ) :
    ∃ l : ℕ, ∀ i ≥ l, ∀ j < k, j ∈ stage i x ↔ j ∈ universal x := by
  have row (j : ℕ) : ∃ l : ℕ, ∀ i ≥ l, j ∈ stage i x ↔ j ∈ universal x := by
    have forward (i : ℕ) : j ∈ stage i x → j ∈ universal x := by
      rintro ⟨n,_,t,_,ht⟩
      exact ⟨n,t,ht⟩
    by_cases e : j ∈ universal x
    · obtain ⟨n,t,ht⟩ := e
      exact ⟨max n t + 1,fun i hi => ⟨forward i,fun _ => ⟨n,by omega,t,by omega,ht⟩⟩⟩
    · exact ⟨0,fun i _ => ⟨forward i,fun h => (e h).elim⟩⟩
  induction k with
  | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := row k
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun i hi j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq | lt
    · exact eq.symm ▸ ha i ((le_max_left _ _).trans hi)
    · exact hb i ((le_max_right _ _).trans hi) j lt

private def cylinders (M : Set V) (f : ℕ → Mixed.Family) : Set ℕ :=
  {z | ∃ j n t, z = cell j (cell n t) ∧
    ∀ y ∈ reals M, matchesBits y n t → y ∈ f j}

private theorem cylinders_mem (h : TransitiveZF M) (hf : Seq M f) :
    cylinders M f ∈ reals M := by
  have d : Definable M (fun v : Env 1 => num (v 0) ∈ cylinders M f) := by
    simp only [cylinders,mem_ofPred_eq]
    apply exNat h
    apply exNat h
    apply exNat h
    have z := ((first M 0).num h).lift.lift.lift
    have j := ((first M 1).num h).lift.lift
    have n := ((first M 2).num h).lift
    have t := (first M 3).num h
    apply ((z.eq (numbered h j (numbered h n t))).congr fun _ _ => nat_inj.eq_iff).and
    apply FilterTest.forallReal h
    have y := (first M 4).toReal h
    exact (matches_def h y n.lift t.lift).imp
      ((y.mem (hf.term h j.lift)).congr fun _ _ => mem_family)
  exact (realAbstraction h (fun _ : Env 0 => fun z => z ∈ cylinders M f) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

/-- Mark every cylinder on which a given output coordinate is forced.
The code does not need to choose the moduli of the finitary tests. -/
theorem universal_diagonal (h : TransitiveZF M) (hf : Seq M f)
    (hf' : ∀ n, Finitary M (f n)) :
    ∃ x ∈ reals M, universal x = {n | x ∈ f n} := by
  let x := cylinders M f
  have hx : x ∈ reals M := cylinders_mem h hf
  refine ⟨x,hx,Set.ext fun j => ?_⟩
  constructor
  · rintro ⟨n,t,ht,a,b,c,e,hd⟩
    obtain ⟨rfl,eq⟩ := cell_injective e
    obtain ⟨rfl,rfl⟩ := cell_injective eq
    exact hd x hx ht
  · intro he
    obtain ⟨n,hn⟩ := hf' j
    obtain ⟨t,ht⟩ := pattern_exists x n
    refine ⟨n,t,ht,j,n,t,rfl,fun y hy hty => ?_⟩
    exact (hn x hx y hy fun i hi => (ht i hi).trans (hty i hi).symm).mp he

end Idempotent_Ultrafilters.Universe.Rel
