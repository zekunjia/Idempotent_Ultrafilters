module

public import Idempotent_Ultrafilters.ProgramJumpTests
public import Idempotent_Ultrafilters.FcProgramTests
public import Idempotent_Ultrafilters.FcOmegaFinite

/-! # A finite elementary proof of the diagonal jump equivalence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Programs

open Henkin PRCode.Vocabulary
open Lambda.Henkin (FiniteTest Frame)

theorem recursion_omega : Proves machines (truthSets.iff omegaJumps) := by
  apply prove
  intro C d
  apply Chain.proof sat_iff_omega_from_finite_tests
  simp only [omegaTests,List.forall_mem_cons]
  exact ⟨d.base machines_ops.toWordOps,d.syntaxTests machines_ops.toSyntaxOps,
    d.domain machines_ops.toDomainOps,
    (FiniteTest.holds_fcList C _).mpr (d.implements.trace_tests machines_ops d.arithmetic),
    (FiniteTest.holds_fcList C _).mpr (d.implements.jump_tests d.arithmetic),
    List.forall_mem_nil _⟩

end Programs

end Idempotent_Ultrafilters.Higher.Fc
