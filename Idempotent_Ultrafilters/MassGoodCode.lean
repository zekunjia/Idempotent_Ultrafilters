module

public import Idempotent_Ultrafilters.MassTrial
public import Idempotent_Ultrafilters.MassActiveTurn
public import Idempotent_Ultrafilters.UniverseBase

/-! # Definability of partial laws with all finite return requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

variable {H W B : V} {k : ℕ} {b c f u t : Env k → V}

theorem Ready.definable (h : TransitiveZF M) (mh : H ∈ M)
    (hb : Term M b) (hc : Term M c) (ht : Term M t) :
    Definable M fun v => Ready M H (b v) (tableWeight (world M H) (c v)) (t v) := by
  unfold Ready
  apply allNat h
  apply stream_uniform h (active_term h mh hb.weaken) _
    (row_term h (Term.param (coords_mem h mh)) ht.weaken ((first M k).num h))
  intro l σ a ha
  exact tableWeight_cut h (Term.param (world_mem h mh)) (hc.weaken.reindex σ) ha

theorem trial_exhausts_def (h : TransitiveZF M) (mh : H ∈ M)
    (hc : Term M c) (hf : Term M f) (hu : Term M u) :
    Definable M fun v => ∀ j,
      Exhausts (tableWeight (world M H) (c v)) (trial M H (f v) (u v) j) := by
  simp only [exhausts_iff,Solves,Filter.eventually_atTop]
  apply allNat h
  apply allNat h
  apply exNat h
  apply exNat h
  apply allNat h
  have i := (first M (k+4)).num h
  apply (Diagonal.le ((first M (k+3)).num h).lift i).imp
  have e := trial_term h mh hf.weaken.weaken.weaken.weaken.weaken
    hu.weaken.weaken.weaken.weaken.weaken ((first M k).num h).lift.lift.lift.lift
    ((first M (k+2)).num h).lift.lift i
  have j := ((first M (k+1)).num h).lift.lift.lift
  exact (Cut.fraction h j j).lt (tableWeight_cut h (Term.param (world_mem h mh))
    hc.weaken.weaken.weaken.weaken.weaken e) h

theorem Good.definable (h : TransitiveZF M) (mh : H ∈ M) (mw : W ∈ M)
    (hb : Term M b) (hc : Term M c) :
    Definable M fun v => Good M H W (b v) (tableWeight (world M H) (c v)) := by
  unfold Good
  apply (Invariant.definable h mh hb hc).and
  apply Definable.and
  · apply Tower.ball h hb
    exact Ready.definable h mh hb.weaken hc.weaken (first M k)
  have p := (Term.param (masks_mem h)).product hb h
  have d : Definable M fun v : Env (k+1) =>
      FiniteV (v 0) → v 0 ⊆ ZFSet.prod (masks M) (b (drop v)) → ∀ U ∈ W, ∀ j,
        Exhausts (tableWeight (world M H) (c (drop v))) (trial M H (v 0) U j) := by
    apply (finiteV_def h (first M k)).imp
    apply (Tower.sub h (first M k) p.weaken).imp
    apply Tower.ball h (Term.param mw)
    exact trial_exhausts_def h mh hc.weaken.weaken (first M k).weaken (first M (k+1))
  apply d.all.congr
  intro v hv
  simp only [Fin.cons_zero,drop_cons]
  exact ⟨fun e F hf sub => e F (finiteV_mem h hf (fun _ m =>
    h.transitive (p.closed v hv) (sub m))) hf sub,fun e F _ => e F⟩

end Idempotent_Ultrafilters.Universe.Mass
