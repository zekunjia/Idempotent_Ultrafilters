module

public import Idempotent_Ultrafilters.UniverseLogic
public import Idempotent_Ultrafilters.UniverseReals
public import Mathlib.SetTheory.ZFC.Ordinal

/-! # The von Neumann ordinal of natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

theorem omega_ordinal : (ZFSet.omega : V).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x hx y hy
    obtain ⟨n,rfl⟩ := mem_omega.mp hx
    obtain ⟨m,_,rfl⟩ := mem_nat_iff.mp hy
    exact nat_mem_omega m
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_omega.mp hx
    clear hx
    induction n with
    | zero => exact ZFSet.isOrdinal_empty
    | succ n ih => exact ZFSet.isOrdinal_succ ih

end Idempotent_Ultrafilters.Universe
