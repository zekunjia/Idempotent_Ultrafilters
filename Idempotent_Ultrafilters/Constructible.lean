module

public import Idempotent_Ultrafilters.CodeCompare
public import Idempotent_Ultrafilters.DefinableBasis
public import Idempotent_Ultrafilters.LevelCondensation

/-! # A parameter-free idempotent when every real is constructible -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Mixed

theorem RealsInL.idempotent (h : RealsInL) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ParameterFree (members U) :=
  h.short.definable_idempotent plain

theorem RealsInL.no_witness (h : RealsInL) :
    ¬ ∃ U : Ultrafilter ℕ, Free U ∧ AvoidsMixed U :=
  h.short.no_witness plain

theorem VEqualsL.idempotent (h : VEqualsL) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ParameterFree (members U) :=
  h.reals.idempotent

theorem VEqualsL.no_witness (h : VEqualsL) :
    ¬ ∃ U : Ultrafilter ℕ, Free U ∧ AvoidsMixed U :=
  h.reals.no_witness

end Idempotent_Ultrafilters.Constructible
