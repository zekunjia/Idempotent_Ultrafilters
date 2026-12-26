module

public import Idempotent_Ultrafilters.RelativeLDef
public import Idempotent_Ultrafilters.UniformWellFormed

/-! # Internal computation of the absolute definable-subset operation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

open Bounded

variable {Y : V} {k : ℕ}

theorem recorded_def (h : TransitiveZF M) {y a : Env k → V} (hy : Term M y) (ha : Term M a) :
    Definable M fun v => Recorded M (y v) (a v) := by
  unfold Recorded
  apply (Tower.sub h ha hy).and
  apply exNat h
  apply Hierarchy.exValue
  have n := ((first M k).num h).lift
  have r := first M (k+1)
  apply (wellFormed_def h (n.succ h) r).and
  apply Hierarchy.exValue
  have s := first M (k+2)
  have w := hy.weaken.weaken.weaken
  apply (assigned_def h w s n.lift).and
  apply Tower.ball h w
  have x := first M (k+3)
  exact (x.mem ha.weaken.weaken.weaken.weaken).iff
    (realizes_def h w.weaken r.weaken.weaken s.weaken x)

theorem step_mem (h : TransitiveZF M) (hy : Y ∈ M) : step Y ∈ M := by
  have d := recorded_def h (Term.param hy) (first M 0)
  obtain ⟨T,mt,et⟩ := d.separate h (internalPower_mem h hy)
  have eq : step Y = T := by
    ext A
    rw [mem_step,et,mem_internalPower,recorded_iff h hy]
    exact (and_iff_right_of_imp (fun a => ⟨a.internal h hy,a.sub⟩)).symm
  rwa [eq]

theorem step_term (h : TransitiveZF M) {y : Env k → V} (hy : Term M y) :
    Term M fun v => step (y v) := by
  apply Term.of_membership h (fun v hv => step_mem h (hy.closed v hv))
  apply (recorded_def h hy.weaken (first M k)).congr
  exact fun v hv => (recorded_iff h (hy.weaken.closed v hv)).trans mem_step.symm

end Idempotent_Ultrafilters.Universe.RelativeL
