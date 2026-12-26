module

public import Idempotent_Ultrafilters.RelUniqueChoice
public import Idempotent_Ultrafilters.RelSequence

/-!
# Coded disjoint supports for a selective limit

For each nonconstant row choose a neighborhood of the limit missed by
that row. On a diagonal set of indices, each row contains all previous
neighborhoods. The sets of first exits form an internal disjoint array.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {f : ℕ → Mixed.Family}
    {U : ℕ → Set ℕ} {S : Set ℕ}

theorem IsUF.finite_inter (hr : IsUF M r) (hs : S.Finite)
    (hm : ∀ i ∈ S, U i ∈ r) : {x | ∀ i ∈ S, x ∈ U i} ∈ r := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa using hr.univ
  | @insert i S _ _ ih =>
    have he : {x | ∀ j ∈ insert i S, x ∈ U j} = U i ∩ {x | ∀ j ∈ S, x ∈ U j} := by
      ext x
      simp
    rw [he]
    exact hr.inter (hm i (mem_insert _ _)) (ih fun j hj => hm j (mem_insert_of_mem _ hj))

theorem separating_rows (h : TransitiveZF M) (hc : DependentChoice M)
    (hr : IsUF M r) (hf : Seq M f) (uf : ∀ i, IsUF M (f i))
    (hs : S ∈ reals M) (hne : ∀ i ∈ S, f i ≠ r) :
    ∃ U : ℕ → Set ℕ, omegaGraph (fun i => real (U i)) ∈ M ∧
      (∀ i, U i ∈ r) ∧ ∀ i ∈ S, (U i)ᶜ ∈ f i := by
  have i := (first M 1).num h
  have x := (Term.var M (1 : Fin 2)).toReal h
  have s : RealTerm M (fun _ : Env 2 => S) := Term.param hs
  have fi := (x.mem (hf.term h i)).congr
    (Q := fun v => asReal (v 1) ∈ f (num (v 0))) fun _ _ => mem_family
  have ri := (x.mem (Term.param hr.internal)).congr
    (Q := fun v => asReal (v 1) ∈ r) fun _ _ => mem_family
  have d := ri.and ((FilterTest.digit i s).imp fi.neg)
  obtain ⟨A,ha,he⟩ := choose_rows h hc (P := fun j Y => Y ∈ r ∧ (j ∈ S → Y ∉ f j))
    d (by
      intro j
      by_cases e : j ∈ S
      · obtain ⟨Y,hy,hy'⟩ := hr.separate (uf j) (hne j e).symm
        exact ⟨Y,hr.subset hy,hy,fun _ => ((uf j).compl_iff (hr.subset hy)).mp hy'⟩
      · exact ⟨univ,hr.subset hr.univ,hr.univ,fun hj => (e hj).elim⟩)
  exact ⟨A,ha,fun j => (he j).1,fun j hj =>
    ((uf j).compl_iff (hr.subset (he j).1)).mpr ((he j).2 hj)⟩

private def exitRow (S : Set ℕ) (U : ℕ → Set ℕ) (i : ℕ) :=
  {x | x ∉ U i ∧ ∀ j ∈ S, j < i → x ∈ U j}

private theorem exit_graph (h : TransitiveZF M) (hs : S ∈ reals M)
    (hu : omegaGraph (fun i => real (U i)) ∈ M) :
    omegaGraph (fun i => real (exitRow S U i)) ∈ M := by
  have ht : RealTerm M (fun v : Env 1 => exitRow S U (num (v 0))) := by
    apply realAbstraction h (fun v x => x ∉ U (num (v 0)) ∧
      ∀ j ∈ S, j < num (v 0) → x ∈ U j)
    have i := ((first M 0).num h).lift
    have x := (first M 1).num h
    apply (FilterTest.digit x (omegaReal h hu i)).neg.and
    apply allNat h
    have j := (first M 2).num h
    have t : RealTerm M (fun _ : Env 3 => S) := Term.param hs
    exact (FilterTest.digit j t).imp (((j.mem i.lift).congr fun _ _ => nat_mem).imp
      (FilterTest.digit x.lift (omegaReal h hu j)))
  obtain ⟨g,hg,eg⟩ := ht.graph_mem h h.infinity
  convert hg using 1
  ext z
  rw [mem_omegaGraph,eg]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp only [num_nat]⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨i,by simpa only [num_nat] using e⟩

theorem Limits.disjoint (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (hr : IsUF M r) (hf : Seq M f) (uf : ∀ i, IsUF M (f i))
    (lf : Limits M p r f) (hn : {n | f n ≠ r} ∈ p) :
    ∃ (D : ℕ → Set ℕ) (H : Set ℕ), omegaGraph (fun i => real (D i)) ∈ M ∧
      H ∈ p ∧ (∀ i ∈ H, D i ∈ f i) ∧ H.Pairwise (fun i j => Disjoint (D i) (D j)) := by
  have ip := of_free wp hp.1
  obtain ⟨U,hu,hu',hn'⟩ := separating_rows h (hc.dependentChoice h)
    hr hf uf (ip.subset hn) (fun _ hi => hi)
  have d : Diagonal.BinaryTest M (fun i j => U i ∈ f j) := by
    intro k a b i j
    exact ((omegaReal h hu i).mem (hf.term h j)).congr fun _ _ => mem_family
  obtain ⟨S,hs,hd⟩ := Pure.diagonal_test h hp d
    (fun i => (lf _ (hr.subset (hu' i))).mp (hu' i))
  let H := S ∩ {n | f n ≠ r}
  have hh : H ∈ p := ip.inter hs hn
  refine ⟨exitRow H U,H,exit_graph h (ip.subset hh) hu,hh,?_,?_⟩
  · intro i hi
    have fin : (H ∩ Iio i).Finite := (finite_Iio i).subset inter_subset_right
    have hm := (uf i).finite_inter (U := U) fin fun j hj => hd j hj.1.1 i hi.1 hj.2
    have he : exitRow H U i = (U i)ᶜ ∩ {x | ∀ j ∈ H ∩ Iio i, x ∈ U j} := by
      ext x
      simp [exitRow]
    rw [he]
    exact (uf i).inter (hn' i hi.2) hm
  · have sep {i j : ℕ} (hi : i ∈ H) (lt : i < j) :
        Disjoint (exitRow H U i) (exitRow H U j) :=
      disjoint_left.mpr fun _ hx hy => hx.1 (hy.2 i hi lt)
    intro i hi j hj ne
    exact (lt_or_gt_of_ne ne).elim (sep hi) fun lt => (sep hj lt).symm

end Idempotent_Ultrafilters.Universe.Rel
