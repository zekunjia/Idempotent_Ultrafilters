module

public import Idempotent_Ultrafilters.RelFrontBase

/-!
# Propagating separators from large sets of successors

A child separator is required only on the successful rows. The other
rows use a constant test. All choices are made in the domain before
taking the limit.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Front

open ForcingName Set

variable {M : Set V} {p : Mixed.Family} {c : V} {s : Set ℕ} {f : ℕ → Mixed.Family}

private theorem choose_tests (h : TransitiveZF M) (hc : DependentChoice M)
    (wp : family p ∈ M) (wc : c ∈ M) (hs : s.Finite) :
    ∃ f : ℕ → Mixed.Family, Seq M f ∧ (∀ i, Computed M p (f i)) ∧
      ∀ i, Good M p c (insert i s) → Separates M p c (insert i s) (f i) := by
  obtain ⟨E,hE,eE⟩ := computed_set h wp
  let P (i : ℕ) (a : V) := a ∈ E ∧
    (Good M p c (insert i s) → Separates M p c (insert i s) (FilterTest.members a))
  have d : Definable M fun v : Env 2 => P (num (v 0)) (v 1) := by
    have t : RealTerm M (fun _ : Env 2 => s) := Term.param (Two.finite_real h hs)
    have a := Term.var M (1 : Fin 2)
    have b := Galvin.insert_term h ((first M 1).num h) t
    exact (a.mem (Term.param hE)).and ((good_def h wp wc b).imp (separates_def h wp wc b a))
  have total (i : ℕ) : ∃ a ∈ M, P i a := by
    by_cases e : Good M p c (insert i s)
    · obtain ⟨u,hu,he⟩ := e
      exact ⟨_,hu.internal,(eE _).mpr ⟨u,rfl,hu⟩,fun _ => by rwa [FilterTest.members_family]⟩
    · have hu : Computed M p (reals M) :=
        .leaf (reals_mem h) ⟨0,fun _ hx _ hy _ => iff_of_true hx hy⟩ (fun _ _ _ hy _ _ => hy)
      exact ⟨_,hu.internal,(eE _).mpr ⟨_,rfl,hu⟩,fun h' => (e h').elim⟩
  obtain ⟨a,ha,ea⟩ := choose_sequence h hc d total
  choose f ef hf using fun i => (eE _).mp (ea i).1
  have eq : (fun i => family (f i)) = a := funext ef
  refine ⟨f,by unfold Seq; rwa [eq],hf,fun i hi => ?_⟩
  have e := (ea i).2 hi
  rwa [← ef i,FilterTest.members_family] at e

theorem limit_internal (h : TransitiveZF M) (wp : family p ∈ M) (hf : Seq M f) :
    ∃ u : Mixed.Family, family u ∈ M ∧ Limits M p u f := by
  let u := {X ∈ reals M | {i | X ∈ f i} ∈ p}
  refine ⟨u,?_,fun X hx => and_iff_right hx⟩
  apply byRule h
  have x := (first M 0).toReal h
  have t := realAbstraction h
    (fun v : Env 1 => fun i => asReal (v 0) ∈ f i)
    ((x.weaken.mem (hf.term h ((first M 1).num h))).congr fun _ _ => mem_family)
  exact (t.mem (Term.param wp)).congr fun _ _ => mem_family

theorem Good.previous (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M) (wc : c ∈ M)
    (hs : s.Finite) (he : {i | Good M p c (insert i s)} ∈ p) : Good M p c s := by
  obtain ⟨f,hf,cf,ef⟩ := choose_tests h hc wp wc hs
  obtain ⟨u,hu,lim⟩ := limit_internal h wp hf
  refine ⟨u,Computed.node hu hf lim cf,?_⟩
  intro X hx Y hy ym ha
  have ok (i : ℕ) (hi : i ∈ {j | Good M p c (insert j s)} ∩ Y) :
      X ∈ f i ∧ Xᶜ ∉ f i := by
    apply ef i hi.1 X hx Y hy ym
    simpa only [insert_union,insert_eq_of_mem (mem_union_right s hi.2)] using ha
  constructor
  · exact (lim X hx).mpr (hp.upward (hp.inter he ym) (hf.test_mem h hx)
      (fun i hi => (ok i hi).1))
  · intro hnot
    obtain ⟨i,hi,hi'⟩ :=
      free_disjoint hp (hp.inter he ym) ((lim _ (compl_mem_reals h hx)).mp hnot)
    exact (ok i hi).2 hi'

end Idempotent_Ultrafilters.Universe.Rel.Front
