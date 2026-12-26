module

public import Idempotent_Ultrafilters.LawRegularSeparation
public import Idempotent_Ultrafilters.UniverseSetTerms

/-!
# Intersections and compact bodies

Sharing an external branch implies a shared internal witness in every
finite cylinder about it. Restricting one family to the cylinder reduces
this assertion to separation of disjoint bodies.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Set

variable {M : Set V} {K L : Mixed.Family}

theorem Closed.inter (hk : Closed M K) (hl : Closed M L) (h : TransitiveZF M) :
    Closed M (K ∩ L) := by
  refine ⟨?_,fun _ e => hk.2.1 e.1,fun A ma d => ?_⟩
  · have eq : family (K ∩ L) = family K ∩ family L := by
      ext z
      rw [ZFSet.mem_inter]
      constructor
      · intro hz
        obtain ⟨X,m,rfl⟩ := mem_family_iff.mp hz
        exact ⟨mem_family.mpr m.1,mem_family.mpr m.2⟩
      · rintro ⟨a,b⟩
        obtain ⟨X,m,rfl⟩ := mem_family_iff.mp a
        exact mem_family.mpr ⟨m,mem_family.mp b⟩
    rw [eq]
    exact internal_inter h hk.1 hl.1
  · exact ⟨hk.2.2 A ma (fun n => (d n).imp fun _ e => ⟨e.1.1,e.2⟩),
      hl.2.2 A ma (fun n => (d n).imp fun _ e => ⟨e.1.2,e.2⟩)⟩

private theorem cylinder_closed (h : TransitiveZF M) (x : ℕ → Bool) (n : ℕ) :
    Closed M {A ∈ reals M | Matches (front n x) A} := by
  refine ⟨?_,fun _ e => e.1,fun A ma d => ⟨ma,?_⟩⟩
  · have m := Two.finite_real h ((finite_Iio n).inter_of_right (bits x))
    refine (Rel.familyAbstraction h (fun _ : Env 0 => Matches (front n x)) ?_).closed
      Fin.elim0 (fun i => Fin.elim0 i)
    have t : Definable M (fun v : Env 1 => ∀ i < n, i ∈ asReal (v 0) ↔
        i ∈ bits x ∩ Iio n) := by
      apply allNat h
      have i := (first M 1).num h
      exact ((i.mem (Term.param (nat_mem_model h n))).congr fun _ _ => nat_mem).imp
        ((FilterTest.digit i ((first M 0).toReal h).weaken).iff
          (FilterTest.digit i (Term.param (mem_reals.mp m))))
    exact t.congr fun _ _ =>
      ⟨fun a i => (a i i.isLt).trans (and_iff_left i.isLt),
       fun a i hi => (a ⟨i,hi⟩).trans (and_iff_left hi).symm⟩
  · obtain ⟨X,⟨_,w⟩,a⟩ := d n
    exact fun i => (a i i.isLt).symm.trans (w i)

theorem Closed.body_inter (hk : Closed M K) (hl : Closed M L)
    (h : TransitiveZF M) (hc : InternalChoice M) :
    body (K ∩ L) = body K ∩ body L := by
  ext x
  constructor
  · intro e
    exact ⟨mem_iInter.mpr fun n => (mem_iInter.mp e n).imp fun _ d => ⟨d.1.1,d.2⟩,
      mem_iInter.mpr fun n => (mem_iInter.mp e n).imp fun _ d => ⟨d.1.2,d.2⟩⟩
  rintro ⟨a,b⟩
  apply mem_iInter.mpr
  intro n
  let U := {A ∈ reals M | Matches (front n x) A}
  have u : x ∈ body (K ∩ U) := by
    apply mem_iInter.mpr
    intro j
    obtain ⟨X,hx,e⟩ := mem_iInter.mp a (max n j)
    exact ⟨X,⟨hx,hk.2.1 hx,fun i => e ⟨i,i.isLt.trans_le (le_max_left n j)⟩⟩,
      fun i => e ⟨i,i.isLt.trans_le (le_max_right n j)⟩⟩
  by_contra bad
  have d : Disjoint (K ∩ U) L :=
    disjoint_left.mpr fun X e f => bad ⟨X,⟨e.1,f⟩,e.2.2⟩
  exact disjoint_left.mp ((hk.inter (cylinder_closed h x n) h).body_disjoint hl h hc d) u b

end Idempotent_Ultrafilters.Universe.Dyadic
