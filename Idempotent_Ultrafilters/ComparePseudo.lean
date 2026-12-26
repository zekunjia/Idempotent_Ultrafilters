module

public import Idempotent_Ultrafilters.CompareReady
public import Idempotent_Ultrafilters.CollapseCount
public import Idempotent_Ultrafilters.UniverseMarginals
public import Idempotent_Ultrafilters.InnerSmallBase

/-!
# Pseudointersections of earlier ultrafilters

Take a covering enumeration of the earlier reals. At step i choose
the least point at least i lying in every enumerated filter member
among the first i entries. The test ignores extraneous outputs of the
enumeration. Definable least-number search keeps the resulting range
in the larger model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem pseudo_of_small (h : TransitiveZF M) (hn : TransitiveZF N)
    {w : Mixed.Family} (hw : family w ∈ N) (hf : Mixed.FreeOn (reals M) w)
    (hs : SmallSet N (family (reals M))) : ∃ X ∈ reals N, Pseudo w X := by
  obtain ⟨f,hf',hu,ht⟩ := hs
  let F (j : ℕ) := applyGraph f (nat j)
  let P (i m : ℕ) := i ≤ m ∧ ∀ j < i, F j ∈ family w → nat m ∈ F j
  have hp : Diagonal.BinaryTest N P := by
    intro k a b ha hb
    apply (Diagonal.le ha hb).and
    apply allNat hn
    have j := (first N k).num hn
    have t := (Term.param hf').app j hn (fun _ _ => hu)
    exact ((j.mem ha.lift).congr fun _ _ => nat_mem).imp
      ((t.mem (Term.param hw)).imp (hb.lift.mem t))
  have finite (i : ℕ) : ∃ A ∈ w, ∀ m ∈ A, ∀ j < i, F j ∈ family w → nat m ∈ F j := by
    induction i with
    | zero => exact ⟨_,hf.univ,fun _ _ _ e => (Nat.not_lt_zero _ e).elim⟩
    | succ i ih =>
      obtain ⟨A,ha,ea⟩ := ih
      by_cases e : F i ∈ family w
      · obtain ⟨B,hb,eb⟩ := mem_family_iff.mp e
        refine ⟨_,hf.inter ha hb,?_⟩
        intro m hm j hj he
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact ea m hm.1 j lt he
        · rw [← eb]
          exact mem_real.mpr hm.2
      · refine ⟨A,ha,?_⟩
        intro m hm j hj he
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact ea m hm j lt he
        · exact (e he).elim
  have he (i : ℕ) : ∃ m, P i m := by
    obtain ⟨A,ha,ea⟩ := finite i
    obtain ⟨C,hc,ec⟩ := free_avoid hf (fun j => {j}) i
      (fun j _ => Two.finite_real h (Set.finite_singleton j)) (fun j _ => hf.free j)
    obtain ⟨m,hm,hm'⟩ := free_disjoint hf ha hc
    exact ⟨m,le_of_not_gt fun lt => ec m hm' m lt rfl,ea m hm⟩
  let g := Diagonal.pick he
  have eg (i) : P i (g i) := Diagonal.pick_spec he i
  refine ⟨Set.range g,Diagonal.range_mem hn (Diagonal.least hn hp he ((first N 1).num hn)),?_,?_⟩
  · exact Set.infinite_of_forall_exists_gt fun i =>
      ⟨g (i+1),Set.mem_range_self _,(eg (i+1)).1⟩
  · intro A ha
    obtain ⟨j,hj⟩ := ht _ (mem_family.mpr (hf.subset ha))
    have eq : F j = real A := hu.apply_eq hj
    apply (Set.finite_range (fun i : Fin (j+1) => g i.val)).subset
    rintro m ⟨⟨i,rfl⟩,hnm⟩
    refine ⟨⟨i,Nat.lt_succ_of_le (le_of_not_gt ?_)⟩,rfl⟩
    intro hji
    have hm := (eg i).2 j hji (eq.symm ▸ mem_family.mpr ha)
    rw [eq,mem_real] at hm
    exact hnm hm

namespace Collapse

variable {D : Set V} {K a : V} {G : Set (P K)}

theorem pseudo_below (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    {B : Set V} (hb : TransitiveZF B)
    (below : B ⊆ (site h (h.transitive e.height ha)).ext (trace a G)) :
    let W := (site h e.height).ext G
    ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w → ∃ X ∈ reals W, Pseudo w X := by
  intro W w hw hf
  have incl := trace_subset h e.height (h.transitive e.height ha) hg
  exact pseudo_of_small hb ((site h e.height).generic_extension h hg)
    (incl (below hw)) hf
    ((stage_countable e h hc hg ha).subset (family_sub.mpr fun _ ha => below ha))

theorem pseudo_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w → ∃ X ∈ reals W, Pseudo w X := by
  exact pseudo_below e h hc hg ha (stage_zf e h hg ha) Set.Subset.rfl

end Collapse

end Idempotent_Ultrafilters.Universe
