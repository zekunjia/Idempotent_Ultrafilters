module

public import Idempotent_Ultrafilters.RelGenCode
public import Idempotent_Ultrafilters.RelProductSeq

/-!
# Closing the generated hierarchy under limits on a large set

The set of indices with generated entries is internal. If it is large,
the other entries can be replaced by a fixed principal ultrafilter.
The replacement sequence has the same limit and is coded in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName
open scoped Classical

variable {M : Set V} {p r : Mixed.Family} {f : ℕ → Mixed.Family}

theorem Seq.gen_mem (hs : Seq M f) (h : TransitiveZF M) (wp : family p ∈ M) :
    {i | Generated M p (f i)} ∈ reals M := by
  obtain ⟨E,he,ee⟩ := generated_mem h wp
  have d := ((hs.term h ((first M 0).num h)).mem (Term.param he)).congr
    (Q := fun v => Generated M p (f (num (v 0)))) fun _ _ => ee _
  exact (realAbstraction h (fun _ : Env 0 => fun i => Generated M p (f i)) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Seq.restrict (hs : Seq M f) (h : TransitiveZF M) {S : Set ℕ}
    (hm : S ∈ reals M) (hr : family r ∈ M) :
    Seq M (fun n => if n ∈ S then f n else r) := by
  let u (i : ℕ) := if i ∈ S then f i else r
  have hu : Term M (fun v : Env 1 => family (u (num (v 0)))) := by
    have i := (first M 0).num h
    have t : RealTerm M (fun _ : Env 1 => S) := Term.param hm
    have d := FilterTest.digit i t
    have a := hs.term h i
    apply Term.of_graph
    · intro v hv
      unfold u
      split
      · exact a.closed _ hv
      · exact hr
    apply ((d.reindex Fin.succ).and ((first M 1).eq a.weaken) |>.or
      ((d.reindex Fin.succ).neg.and ((first M 1).eq (Term.param hr)))).congr
    intro v _
    change (num (v 1) ∈ S ∧ v 0 = family (f (num (v 1))) ∨
      num (v 1) ∉ S ∧ v 0 = family r) ↔ v 0 = family (u (num (v 1)))
    by_cases e : num (v 1) ∈ S <;> simp [u,e]
  exact asSeq h hu

theorem Generated.of_large (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p)
    (hr : IsUF M r) (hs : Seq M f) (hl : Limits M p r f)
    (hg : {i | Generated M p (f i)} ∈ p) : Generated M p r := by
  let S := {i | Generated M p (f i)}
  let g (i : ℕ) := if i ∈ S then f i else point M 0
  have seq : Seq M g := hs.restrict h (hp.subset hg) (point_uf h 0).internal
  have eq (i : ℕ) (hi : i ∈ S) : g i = f i := by simp [g,hi]
  apply Generated.limit hr seq
  · intro A ha
    rw [hl A ha]
    constructor
    · intro e
      apply hp.upward (hp.inter hg e) (seq.test_mem h ha)
      exact fun i hi => show A ∈ g i by rw [eq i hi.1]; exact hi.2
    · intro e
      apply hp.upward (hp.inter hg e) (hs.test_mem h ha)
      exact fun i hi => show A ∈ f i by rw [← eq i hi.1]; exact hi.2
  · intro i
    unfold g
    split
    · exact ‹i ∈ S›
    · exact Generated.principal 0

end Idempotent_Ultrafilters.Universe.Rel
