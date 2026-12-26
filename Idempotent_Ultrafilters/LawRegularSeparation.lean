module

public import Idempotent_Ultrafilters.LawRegularCompact

/-!
# Separation of the two compact bodies

If two internal closed families shared even an external branch, their
common prefix test would have a solution in every choice model with
those same reals. This allows the two compact cores to be chosen
externally disjoint as well.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Set

variable {M N : Set V} {K L : Mixed.Family}

private def fit (K : Mixed.Family) (n : ℕ) (A : Set ℕ) :=
  ∃ X ∈ K, ∀ i < n, i ∈ X ↔ i ∈ A

private theorem fit_test (h : TransitiveZF M) (hk : Closed M K)
    {l : ℕ} {n : Env l → ℕ} {a : Env l → Set ℕ}
    (hn : Number M n) (ha : RealTerm M a) : Definable M (fun v => fit K (n v) (a v)) := by
  have z : Definable M fun v =>
      ∃ X ∈ reals M, X ∈ K ∧ ∀ i < n v, i ∈ X ↔ i ∈ a v := by
    apply exReal h
    have x := (first M l).toReal h
    apply ((x.mem (Term.param hk.1)).congr fun _ _ => mem_family).and
    apply allNat h
    have i := (first M (l+1)).num h
    exact ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
      ((FilterTest.digit i x.weaken).iff (FilterTest.digit i ha.weaken.weaken))
  exact z.congr fun _ _ =>
    ⟨fun ⟨x,_,a,b⟩ => ⟨x,a,b⟩,fun ⟨x,a,b⟩ => ⟨x,hk.2.1 a,a,b⟩⟩

private theorem fit_congr {n : ℕ} {A B : Set ℕ}
    (e : ∀ i < n, i ∈ A ↔ i ∈ B) : fit K n A ↔ fit K n B :=
  ⟨fun ⟨x,a,b⟩ => ⟨x,a,fun i hi => (b i hi).trans (e i hi)⟩,
   fun ⟨x,a,b⟩ => ⟨x,a,fun i hi => (b i hi).trans (e i hi).symm⟩⟩

theorem Closed.body_disjoint (hk : Closed M K) (hl : Closed M L)
    (h : TransitiveZF M) (hc : InternalChoice M) (e : Disjoint K L) :
    Disjoint (body K) (body L) := by
  let Q := fun n A (_ _ : Set ℕ) => fit K n A ∧ fit L n A
  have d : Rel.Profile.LocalTest M Q := by
    intro l n a r u hn ha _ _
    exact (fit_test h hk hn ha).and (fit_test h hl hn ha)
  have f : Rel.Profile.FiniteTest Q := fun n => ⟨n,fun _ _ _ _ _ _ t =>
    and_congr (fit_congr (fun i hi => (t i hi).1)) (fit_congr (fun i hi => (t i hi).1))⟩
  apply disjoint_left.mpr
  intro x k l
  have p (A : Mixed.Family) (ha : x ∈ body A) (n) : fit A n (bits x) := by
    obtain ⟨X,a,t⟩ := mem_iInter.mp ha n
    exact ⟨X,a,fun i hi => t ⟨i,hi⟩⟩
  have q (n) : Q n (bits x) ∅ ∅ := ⟨p K k n,p L l n⟩
  obtain ⟨A,a,_,_,_,_,all,_⟩ :=
    Rel.Profile.local_approximation h hc d f (R := ∅) (U := ∅) q 0
  exact disjoint_left.mp e (hk.2.2 A a (fun n => (all n).1))
    (hl.2.2 A a (fun n => (all n).2))

end Idempotent_Ultrafilters.Universe.Dyadic
