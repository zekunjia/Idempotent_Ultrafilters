module

public import Idempotent_Ultrafilters.FefermanLabelWindow

/-! # A common internal well-order of all permitted real labels

For a fixed block and spare row, all windows are computed in the same
finite extension. That extension has choice, and its well-order of its
own reals stays a well-order on that set in the finite-stage real model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {h : TransitiveZF M} {G : Set (P rows)} {c : V}

theorem ordered_labels (hg : (cohen h).GroundGeneric G) (hl : M = RelativeL.build M ∅)
    (hc : InternalChoice M) (ac : block c) (k : ℕ) :
    OrderedLabels (model h G) (labels h G c k) := by
  let b := ac.insert_spare k
  let W := stage h G b.1 b.2
  let F := window h G ac k
  have w : TransitiveZF W := stage_zf h hg b.1 b.2
  have lo : M ⊆ W := (site h (stage_mem h b.1 b.2)).includes h (stage_generic h hg b.1 b.2).1
  have hi : W ⊆ model h G := stage_inside hg hl b.1 b.2
  have mc : c ∈ W := lo (stage_mem h ac.1 ac.2)
  have mf : F ∈ W :=
    (site h (stage_mem h b.1 b.2)).generic_mem h (stage_generic h hg b.1 b.2).1
  have mt : tests h ∈ W := lo (internalPower_mem h (data_mem h))
  have sub (n : ℕ) : labels h G c k n ⊆ reals W := by
    intro X hx
    obtain ⟨t,m,rfl⟩ := (labels_iff h ac k n X).mp hx
    exact (observed_term w mf mc k (n := fun _ : Env 0 => n) (Term.param (nat_mem_model w n))
      (Term.param (w.transitive mt m))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have view (n : ℕ) : family (labels h G c k n) =
      ZFSet.sep (fun x => ∃ t ∈ tests h, real (observed F c k n t) = x) (family (reals W)) := by
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep,mem_family_iff]
    constructor
    · rintro ⟨X,a,rfl⟩
      refine ⟨mem_family.mpr (sub _ a),?_⟩
      obtain ⟨t,m,e⟩ := (labels_iff h ac k n _).mp a
      exact ⟨t,m,congrArg real e⟩
    rintro ⟨_,t,m,rfl⟩
    exact ⟨_,(labels_iff h ac k n _).mpr ⟨t,m,rfl⟩,rfl⟩
  obtain ⟨L,mL,well⟩ := stage_order hg hc b.1 b.2
  refine ⟨hi ?_,fun n _ a => hi (sub n a),_,hi (reals_mem w),_,hi mL,well,?_⟩
  · rw [funext view]
    apply omegaGraph_of_term w
    apply (Term.param (reals_mem w)).comprehend w
    apply Tower.bex w (Term.param mt)
    exact (observed_term w mf mc k ((first W 0).num w).lift.lift (first W 2)).eq
      (first W 1).weaken
  · intro n x a
    rw [view n] at a
    exact (ZFSet.mem_sep.mp a).1

end Idempotent_Ultrafilters.Universe.Feferman
