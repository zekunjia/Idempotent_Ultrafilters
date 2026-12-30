module

public import Idempotent_Ultrafilters.RelUniqueChoice
public import Idempotent_Ultrafilters.RelSequence

/-!
# Uniqueness of nonconstant selective presentations in a transitive model

After diagonal thinning, every later pair of ultrafilters contains the
earlier neighborhoods of the limit. Assign each number to the first
neighborhood it misses and use the corresponding distinguishing row.
This single separating real is defined by number quantification from
internal arrays and the selected set of indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {f g : ℕ → Mixed.Family}
    {A U : ℕ → Set ℕ} {S : Set ℕ}

private def before (S : Set ℕ) (U : ℕ → Set ℕ) (i : ℕ) : Set ℕ :=
  {x | ∀ j ∈ S, j < i → x ∈ U j}

private theorem before_mem (hr : IsUF M r) (i : ℕ)
    (he : ∀ j ∈ S, j < i → U j ∈ r) : before S U i ∈ r := by
  induction i with
  | zero =>
    have eq : before S U 0 = univ := by ext; simp [before]
    exact eq.symm ▸ hr.univ
  | succ i ih =>
    have hi := ih fun j hj lt => he j hj (Nat.lt_succ_of_lt lt)
    by_cases e : i ∈ S
    · have eq : before S U (i+1) = before S U i ∩ U i := by
        ext x
        exact ⟨fun u => ⟨fun j hj lt => u j hj (Nat.lt_succ_of_lt lt),
          u i e (Nat.lt_succ_self i)⟩,fun u j hj lt =>
            (Nat.le_of_lt_succ lt).eq_or_lt.elim (fun eq => eq.symm ▸ u.2)
              (fun lt => u.1 j hj lt)⟩
      rw [eq]
      exact hr.inter hi (he i e (Nat.lt_succ_self i))
    · have eq : before S U (i+1) = before S U i := by
        ext x
        exact ⟨fun u j hj lt => u j hj (Nat.lt_succ_of_lt lt),
          fun u j hj lt => u j hj (lt_of_le_of_ne (Nat.le_of_lt_succ lt)
            fun h => e (h ▸ hj))⟩
      rwa [eq]

private def separator (S : Set ℕ) (A U : ℕ → Set ℕ) :=
  {x | ∃ i ∈ S, x ∈ A i ∧ x ∉ U i ∧ x ∈ before S U i}

private theorem separator_mem (h : TransitiveZF M) (hs : S ∈ reals M)
    (ha : omegaGraph (fun i => real (A i)) ∈ M)
    (hu : omegaGraph (fun i => real (U i)) ∈ M) : separator S A U ∈ reals M := by
  have d : Definable M (fun v : Env 1 => num (v 0) ∈ separator S A U) := by
    unfold separator
    simp only [mem_ofPred_eq]
    apply exNat h
    have x := ((first M 0).num h).lift
    have i := (first M 1).num h
    have t : RealTerm M (fun _ : Env 2 => S) := Term.param hs
    apply (FilterTest.digit i t).and
    apply (FilterTest.digit x (omegaReal h ha i)).and
    apply (FilterTest.digit x (omegaReal h hu i)).neg.and
    change Definable M fun v : Env 2 => ∀ j ∈ S, j < num (v 0) → num (drop v 0) ∈ U j
    apply allNat h
    have j := (first M 2).num h
    exact (FilterTest.digit j t.weaken).imp (((j.mem i.lift).congr
      fun _ _ => nat_mem).imp (FilterTest.digit x.lift (omegaReal h hu j)))
  exact (realAbstraction h (fun _ : Env 0 => fun x => x ∈ separator S A U) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Limits.unique_dc (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (hr : IsUF M r) (hf : Seq M f) (hg : Seq M g)
    (uf : ∀ i, IsUF M (f i)) (ug : ∀ i, IsUF M (g i))
    (lf : Limits M p r f) (lg : Limits M p r g)
    (hn : {n | f n ≠ r} ∈ p) (hm : {n | g n ≠ r} ∈ p) : {n | f n = g n} ∈ p := by
  have ip := of_free wp hp.1
  by_contra ne
  let W := {i | f i ≠ r ∧ g i ≠ r ∧ f i ≠ g i}
  have hw : W ∈ p := ip.inter hn (ip.inter hm ((ip.compl_iff (hf.eq_mem h hg)).mpr ne))
  obtain ⟨A,U,ha,hu,ur,dist⟩ := distinguishing_rows h hc
    hr hf hg uf ug (ip.subset hw) (fun _ e => e)
  let R (i j : ℕ) := U i ∈ f j ∧ U i ∈ g j
  have d : Diagonal.BinaryTest M R := by
    intro k a b ia jb
    have t := omegaReal h hu ia
    exact ((t.mem (hf.term h jb)).congr fun _ _ => mem_family).and
      ((t.mem (hg.term h jb)).congr fun _ _ => mem_family)
  obtain ⟨H,hH,hd⟩ := Pure.diagonal_test h hp d (fun i =>
    ip.inter ((lf _ (hr.subset (ur i))).mp (ur i)) ((lg _ (hr.subset (ur i))).mp (ur i)))
  let I := H ∩ W
  have hI : I ∈ p := ip.inter hH hw
  let Z := separator I A U
  have hz : Z ∈ reals M := separator_mem h (ip.subset hI) ha hu
  have zr : Z ∈ r := by
    apply (lf Z hz).mpr
    apply ip.upward hI (hf.test_mem h hz)
    intro i hi
    obtain ⟨ai,_,uif,_⟩ := dist i hi.2
    have bu : before I U i ∈ f i :=
      before_mem (uf i) i fun j hj lt => (hd j hj.1 i hi.1 lt).1
    have ui := ((uf i).compl_iff (hr.subset (ur i))).mpr uif
    exact (uf i).upward ((uf i).inter ai ((uf i).inter ui bu)) hz
      (fun x hx => ⟨i,hi,hx.1,hx.2.1,hx.2.2⟩)
  obtain ⟨i,hi,zi⟩ := ip.nonempty (ip.inter hI ((lg _ hz).mp zr))
  obtain ⟨ai,aig,_,uig⟩ := dist i hi.2
  have bu : before I U i ∈ g i :=
    before_mem (ug i) i fun j hj lt => (hd j hj.1 i hi.1 lt).2
  have ui := ((ug i).compl_iff (hr.subset (ur i))).mpr uig
  have ac := ((ug i).compl_iff ((uf i).subset ai)).mpr aig
  obtain ⟨x,hx,ax,ux,bx⟩ := (ug i).nonempty ((ug i).inter zi
    ((ug i).inter ac ((ug i).inter ui bu)))
  obtain ⟨j,hj,aj,uj,bj⟩ := hx
  rcases lt_trichotomy i j with e | rfl | e
  · exact ux (bj i hi e)
  · exact ax aj
  · exact uj (bx j hj e)

theorem Limits.unique (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (hr : IsUF M r) (hf : Seq M f) (hg : Seq M g)
    (uf : ∀ i, IsUF M (f i)) (ug : ∀ i, IsUF M (g i))
    (lf : Limits M p r f) (lg : Limits M p r g)
    (hn : {n | f n ≠ r} ∈ p) (hm : {n | g n ≠ r} ∈ p) : {n | f n = g n} ∈ p :=
  Limits.unique_dc h (hc.dependentChoice h) hp wp hr hf hg uf ug lf lg hn hm

end Idempotent_Ultrafilters.Universe.Rel
