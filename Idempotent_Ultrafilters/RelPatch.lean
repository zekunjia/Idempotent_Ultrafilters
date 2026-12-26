module

public import Idempotent_Ultrafilters.RelTestDef
public import Idempotent_Ultrafilters.RelProductSeq
public import Idempotent_Ultrafilters.UniverseArrays

/-!
# Combining arrays of finitary tests over disjoint supports

The patched sequence uses the unique index assigned to a coordinate
when there is one, and the zeroth array elsewhere. Both the selector
and its application to the nested array are internal to the domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V}

def ContinuousRows (M : Set V) (f : ℕ → Mixed.Family) :=
  Seq M f ∧ ∀ i, Finitary M (f i)

open FilterTest in
theorem continuousRows_def (h : TransitiveZF M) {k : ℕ} {z : Env k → V} (hz : Term M z) :
    Definable M fun v => ∃ f, ContinuousRows M f ∧
      omegaGraph (fun i => family (f i)) = z v := by
  have t : Definable M fun v => ∃ y ∈ M, GenCode.Rows y (z v) ∧
      ∀ b ∈ y, family (members b) = b ∧ Finitary M (members b) := by
    apply Hierarchy.exValue
    apply (GenCode.rows_def h (first M k) hz.weaken).and
    apply Tower.ball h (first M k)
    exact (code h (first M (k+1))).and (finitary_def h (first M (k+1)))
  apply t.congr
  intro v hv
  constructor
  · rintro ⟨_,_,⟨s,rfl,es⟩,e⟩
    have row (i : ℕ) := e (s i) (ZFSet.mem_range.mpr ⟨i,rfl⟩)
    have eq : omegaGraph (fun i => family (members (s i))) = z v :=
      (congrArg omegaGraph (funext fun i => (row i).1)).trans es.symm
    exact ⟨fun i => members (s i),⟨by unfold Seq; rw [eq]; exact hz.closed v hv,
      fun i => (row i).2⟩,eq⟩
  · rintro ⟨f,⟨seq,fin⟩,ef⟩
    refine ⟨_,Fusion.range_mem h seq,⟨_,rfl,ef.symm⟩,?_⟩
    intro b hb
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hb
    rw [members_family]
    exact ⟨rfl,fin i⟩

private theorem row_selector (h : TransitiveZF M) {H : Set ℕ} (hH : H ∈ reals M)
    {D : ℕ → Set ℕ} (d : omegaGraph (fun n => real (D n)) ∈ M)
    (hp : H.Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ a : ℕ → ℕ, Number M (fun v : Env 1 => a (num (v 0))) ∧
      ∀ i ∈ H, ∀ j ∈ D i, a j = i := by
  classical
  let I (j i : ℕ) := i ∈ H ∧ j ∈ D i
  let a (j : ℕ) := if e : ∃ i, I j i then e.choose else 0
  have selected (i : ℕ) (hi : i ∈ H) (j : ℕ) (hj : j ∈ D i) : a j = i := by
    have e : ∃ k, I j k := ⟨i,hi,hj⟩
    rw [show a j = e.choose by simp [a,e]]
    exact by_contra fun hn => disjoint_left.mp
      (hp e.choose_spec.1 hi hn) e.choose_spec.2 hj
  refine ⟨a,?_,selected⟩
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have i := (first M 1).num h
  have j := ((first M 0).num h).lift
  have t : RealTerm M (fun _ : Env 2 => H) := Term.param hH
  have exist : Definable M (fun v : Env 2 => ∃ k, I (num (v 1)) k) := by
    apply exNat h
    have k := (first M 2).num h
    exact (FilterTest.digit k t.weaken).and (FilterTest.digit j.lift (omegaReal h d k))
  have test := (FilterTest.digit i t).and (FilterTest.digit j (omegaReal h d i))
  apply (((first M 1).mem (Term.param h.infinity)).and
    (test.or (exist.neg.and ((first M 1).eq (Term.param (nat_mem_model h 0)))))).congr
  intro v _
  change (v 0 ∈ ZFSet.omega ∧ (I (num (v 1)) (num (v 0)) ∨
    (¬∃ k, I (num (v 1)) k) ∧ v 0 = nat 0)) ↔ v 0 = nat (a (num (v 1)))
  constructor
  · rintro ⟨hm,⟨hi,hj⟩|⟨e,hz⟩⟩
    · rw [selected _ hi _ hj,nat_num hm]
    · simpa only [a,dite_eq_right e] using hz
  · intro e
    rw [e,num_nat]
    refine ⟨nat_mem_omega _,?_⟩
    by_cases ex : ∃ k, I (num (v 1)) k
    · exact Or.inl (by simpa only [a,dite_eq_left ex] using ex.choose_spec)
    · exact Or.inr ⟨ex,by rw [show a (num (v 1)) = 0 by simp [a,ex]]⟩

theorem patch (h : TransitiveZF M) {H : Set ℕ} (hH : H ∈ reals M)
    {u : ℕ → Mixed.Family} (hu : ∀ i, IsUF M (u i))
    {D : ℕ → Set ℕ} (d : omegaGraph (fun n => real (D n)) ∈ M)
    (hd : ∀ i ∈ H, D i ∈ u i)
    (hp : H.Pairwise fun i j => Disjoint (D i) (D j))
    {F : ℕ → ℕ → Mixed.Family} (hc : ∀ i, ContinuousRows M (F i))
    (hs : omegaGraph (fun i => omegaGraph (fun j => family (F i j))) ∈ M) :
    ∃ g, ContinuousRows M g ∧ ∀ i ∈ H, ∀ x ∈ reals M,
      {j | x ∈ g j} ∈ u i ↔ {j | x ∈ F i j} ∈ u i := by
  obtain ⟨a,ha,sel⟩ := row_selector h hH d hp
  let g (j : ℕ) := F (a j) j
  have next := Diagonal.term h hs ha
  have t : Term M fun v : Env 1 => family (g (num (v 0))) := by
    have s := next.app ((first M 0).num h) h (fun _ _ => Diagonal.functional _)
    have eq (i j : ℕ) : applyGraph (omegaGraph (fun k => family (F i k))) (nat j) =
        family (F i j) := (Diagonal.functional _).apply_eq (pair_mem_omegaGraph.mpr rfl)
    simpa only [eq] using s
  have seq : Seq M g := asSeq h t
  refine ⟨g,⟨seq,fun j => (hc _).2 j⟩,?_⟩
  intro i hi x hx
  constructor
  · intro e
    apply (hu i).upward ((hu i).inter (hd i hi) e) ((hc i).1.test_mem h hx)
    intro j hj
    have hg : x ∈ F (a j) j := hj.2
    rwa [sel i hi j hj.1] at hg
  · intro e
    apply (hu i).upward ((hu i).inter (hd i hi) e) (seq.test_mem h hx)
    intro j hj
    change x ∈ F (a j) j
    rw [sel i hi j hj.1]
    exact hj.2

end Idempotent_Ultrafilters.Universe.Rel
