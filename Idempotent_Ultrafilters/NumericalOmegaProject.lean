module

public import Idempotent_Ultrafilters.NumericalDiagonal
public import Idempotent_Ultrafilters.NumericalOmega
public import Idempotent_Ultrafilters.NumericalTrace

/-! # Projection from the first diagonal jump -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

/-- The generated program emits a single positive query at the paired input
and certificate. Reading its diagonal entry at level one projects the oracle. -/
theorem OmegaJumps.projects {C : Frame indexed} [l : C.JumpLaws] [C.ShortTraces]
    (h : C.OmegaJumps) : C.Projects := by
  let c := projector.code
  have gen := projector.generate C (List.forall_mem_append.mp l.checks).1
  constructor
  intro f
  obtain ⟨t,h₀,hs⟩ := h f
  let loc := fun i => C.binary indexNat_pr (C.numeral c) i
  have address : Poly C [N] (fun e => loc e.2) :=
    (Poly.const (C.numeral c)).binary indexNat_pr Poly.last
  obtain ⟨g,hg⟩ := Poly.to_function (f := fun i =>
    C.read t (C.pair (C.succ C.zero) (loc i)))
    (Poly.read t ((Poly.const (C.succ C.zero)).pair address))
  refine ⟨g,fun i => ?_⟩
  rw [hg]
  refine (hs C.zero (loc i)).trans ((gen (C.column t C.zero) i).trans
    (exists_congr fun w => ?_))
  exact (C.trace_one_yes _ (C.pair i w)).trans (h₀ _)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
