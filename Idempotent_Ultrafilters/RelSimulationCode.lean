module

public import Idempotent_Ultrafilters.RelSimulateLeaf
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-! # Choosing a coded sequence of continuous simulations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open GenCode

def SimCode (M : Set V) (u r : Mixed.Family) (z : V) :=
  ∃ g, ContinuousRows M g ∧ omegaGraph (fun i => family (g i)) = z ∧ Simulates M u r g

theorem simCode_def (h : TransitiveZF M) {k : ℕ} {a b : Env k → Mixed.Family} {z : Env k → V}
    (ha : Term M fun v => family (a v)) (hb : Term M fun v => family (b v)) (hz : Term M z) :
    Definable M fun v => SimCode M (a v) (b v) (z v) := by
  have d : Definable M fun v => ∃ y ∈ M, Rows y (z v) ∧ ∀ x ∈ reals M,
      (universal x ∉ a v ↔ trace y (z v) x ∈ b v) := by
    apply Hierarchy.exValue
    apply (rows_def h (first M k) hz.weaken).and
    apply FilterTest.forallReal h
    have x := (first M (k+1)).toReal h
    have t := trace_term h (first M k).weaken hz.weaken.weaken x
    exact ((universal_term h x |>.mem ha.weaken.weaken).congr fun _ _ => mem_family).neg.iff
      ((t.mem hb.weaken.weaken).congr fun _ _ => mem_family)
  apply ((continuousRows_def h hz).and d).congr
  intro v _
  constructor
  · rintro ⟨⟨g,hg,eg⟩,y,_,⟨s,rfl,es⟩,d⟩
    refine ⟨g,hg,eg,?_⟩
    have e : s = fun i => family (g i) := by
      funext i
      apply pair_mem_omegaGraph.mp
      rw [← es,← eg]
      simp
    intro x hx
    have b := d x hx
    rw [es,e,trace_range] at b
    simpa only [mem_family] using b
  · rintro ⟨g,hg,eg,hs⟩
    refine ⟨⟨g,hg,eg⟩,_,Fusion.range_mem h hg.1,⟨_,rfl,eg.symm⟩,?_⟩
    intro x hx
    rw [← eg,trace_range]
    simpa only [mem_family] using hs x hx

theorem choose_simulations (h : TransitiveZF M) (hc : DependentChoice M)
    (hf : Seq M f) (hg : Seq M g) {H : Set ℕ} (hh : H ∈ reals M)
    (he : ∀ i ∈ H, ∃ s, ContinuousRows M s ∧ Simulates M (f i) (g i) s) :
    ∃ F : ℕ → ℕ → Mixed.Family, (∀ i, ContinuousRows M (F i)) ∧
      omegaGraph (fun i => omegaGraph (fun j => family (F i j))) ∈ M ∧
      ∀ i ∈ H, Simulates M (f i) (g i) (F i) := by
  let P (i : ℕ) (z : V) := (∃ s, ContinuousRows M s ∧ omegaGraph (fun j => family (s j)) = z)
    ∧ (i ∈ H → SimCode M (f i) (g i) z)
  have d : Definable M fun v : Env 2 => P (num (v 0)) (v 1) := by
    let i := (first M 1).num h
    have a : RealTerm M (fun _ : Env 2 => H) := Term.param hh
    exact (continuousRows_def h (Term.var M 1)).and ((FilterTest.digit i a).imp
      (simCode_def h (hf.term h i) (hg.term h i) (Term.var M 1)))
  have total (i : ℕ) : ∃ z ∈ M, P i z := by
    by_cases e : i ∈ H
    · obtain ⟨s,hs,es⟩ := he i e
      exact ⟨_,hs.1,⟨s,hs,rfl⟩,fun _ => ⟨s,hs,rfl,es⟩⟩
    · exact ⟨_,Seq.const h (reals_mem h),⟨_,⟨Seq.const h (reals_mem h),
        fun _ => ⟨0,fun _ a _ b _ => iff_of_true a b⟩⟩,rfl⟩,fun hi => (e hi).elim⟩
  obtain ⟨s,hs,sp⟩ := choose_sequence h hc d total
  choose F hf' ef using fun i => (sp i).1
  refine ⟨F,hf',by rwa [show (fun i => omegaGraph (fun j => family (F i j))) = s from funext ef],?_⟩
  intro i hi
  obtain ⟨a,_,ea,ha⟩ := (sp i).2 hi
  have e : F i = a := by
    funext j
    apply family_inj
    apply (pair_mem_omegaGraph (s := fun j => family (F i j)) (i := j)).mp
    rw [ef,← ea]
    simp
  rwa [e]

end Idempotent_Ultrafilters.Universe.Rel
