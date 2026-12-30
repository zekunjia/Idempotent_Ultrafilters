module

public import Idempotent_Ultrafilters.GeneratedTransferCode
public import Idempotent_Ultrafilters.RelFrontStep

/-!
# Absoluteness of generated ultrafilters between models with the same reals

Dependent choice in the source suffices to code a derivation by a real.
Evaluation in the target does not need choice: uniqueness and Replacement
recover each internal sequence of ultrafilters from the codes of the children.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M N : Set V} {p q : Mixed.Family} {c : Set ℕ}

namespace Iteration

theorem exists_code (d : Generated M p q) (h : TransitiveZF M)
    (dc : DependentChoice M) (wp : family p ∈ M) :
    ∃ c ∈ reals M, Reads M p c q := by
  induction d with
  | principal n =>
    refine ⟨{0,n+1},Two.finite_real h (Set.finite_singleton _ |>.insert _),
      .leaf n (by simp) ?_⟩
    intro i
    simp
  | @limit r f hr hf e _ ih =>
    have a := (Term.var M (1 : Fin 2)).toReal h
    have b := hf.term h ((first M 1).num h)
    obtain ⟨s,ms,ds⟩ := choose_rows h dc (P := fun i x => Reads M p x (f i))
      (reads_def h wp a b) ih
    refine ⟨join s,join_mem h ms,.node (join_zero s) hr hf e (fun i => ?_)⟩
    rw [child_join]
    exact ds i

/-- Recover the graph in the target by evaluating each child, rather
than importing an external countable sequence of families. -/
theorem child_sequence (h : TransitiveZF M) (wp : family p ∈ M) (mc : c ∈ reals M)
    {f : ℕ → Mixed.Family} (d : ∀ i, Reads M p (child c i) (f i)) :
    Seq M f := by
  apply omegaGraph_of_term h
  apply Term.of_graph
  · intro v _
    exact ((d _).generated.uf h).internal
  have hr := rule_def h wp (first M 1) (Term.var M (1 : Fin 2))
  have a : RealTerm M (fun _ : Env 2 => c) := Term.param mc
  have i := ((first M 0).num h).lift
  have ct := child_term h a i
  apply (derivable_def h hr (ct.pair (first M 1) h)).congr
  intro v hv
  constructor
  · intro hd
    obtain ⟨s,_,u,e,read⟩ := of_derivable hd h
    obtain ⟨cs,eq⟩ := ZFSet.pair_inj.mp e
    rw [real_inj cs] at read
    have z := (d (num (drop v 0))).unique read
    exact eq.symm.trans (congrArg family z)
  · intro eq
    change v 0 = family (f (num (drop v 0))) at eq
    have ok := (d (num (drop v 0))).derivable h (ct.closed _ hv)
    exact eq.symm ▸ ok

/-- All information needed to evaluate a real code travels with that
code, even when the target model does not have choice. -/
theorem Reads.transfer (d : Reads N p c q) (h : TransitiveZF M)
    (same : reals M = reals N) (wp : family p ∈ M) (mc : c ∈ reals M) :
    Reads M p c q := by
  induction d with
  | @leaf s n mark label =>
    have eq : point N n = point M n := by unfold point; rw [same]
    rw [eq]
    exact .leaf n mark label
  | @node s r f mark hr _ e _ ih =>
    have ds (i : ℕ) : Reads M p (child s i) (f i) := by
      have a : RealTerm M (fun _ : Env 0 => s) := Term.param mc
      have j : Number M (fun _ : Env 0 => i) := Term.param (nat_mem_model h i)
      exact ih i ((child_term h a j).closed Fin.elim0 (fun k => Fin.elim0 k))
    have hf := child_sequence h wp mc ds
    have l : Limits M p r f := by unfold Limits; rw [same]; exact e
    obtain ⟨u,mu,lu⟩ := Front.limit_internal h wp hf
    have z : u = r := by
      have su := domain h mu
      have sr : r ⊆ reals M := same.symm ▸ hr.subset
      exact Subset.antisymm
        (fun _ ha => (l _ (su ha)).mpr ((lu _ (su ha)).mp ha))
        (fun _ ha => (lu _ (sr ha)).mpr ((l _ (sr ha)).mp ha))
    have h' : IsUF M r := by
      rw [z] at mu
      exact ⟨mu,by rw [same]; exact hr.subset,hr.univ,hr.empty,
        fun a b t => hr.upward a (same ▸ b) t,hr.inter,fun _ a => hr.either _ (same ▸ a)⟩
    exact .node mark h' hf l ds

end Iteration

theorem Generated.ascend (d : Generated M p q) (sub : M ⊆ N)
    (same : reals M = reals N) : Generated N p q := by
  induction d with
  | principal n =>
    have eq : point M n = point N n := by unfold point; rw [same]
    rw [eq]
    exact .principal n
  | @limit r f hr hf e _ ih =>
    have h' : IsUF N r :=
      ⟨sub hr.internal,by rw [← same]; exact hr.subset,hr.univ,hr.empty,
        fun a b t => hr.upward a (same.symm ▸ b) t,hr.inter,
        fun _ a => hr.either _ (same.symm ▸ a)⟩
    exact .limit h' (sub hf) (by unfold Limits; rw [← same]; exact e) ih

theorem Generated.descend (d : Generated N p q) (h : TransitiveZF M)
    (n : TransitiveZF N) (same : reals M = reals N) (dc : DependentChoice N)
    (wp : family p ∈ M) (wp' : family p ∈ N) : Generated M p q := by
  obtain ⟨s,ms,ds⟩ := Iteration.exists_code d n dc wp'
  exact (ds.transfer h same wp (same.symm ▸ ms)).generated

theorem generated_iff_of_same_reals (h : TransitiveZF M) (n : TransitiveZF N)
    (sub : M ⊆ N) (same : reals M = reals N) (dc : DependentChoice N)
    (wp : family p ∈ M) : Generated M p q ↔ Generated N p q :=
  ⟨fun d => d.ascend sub same,fun d => d.descend h n same dc wp (sub wp)⟩

end Idempotent_Ultrafilters.Universe.Rel
