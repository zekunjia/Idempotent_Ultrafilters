module

public import Idempotent_Ultrafilters.LambdaFiniteQueries
public import Idempotent_Ultrafilters.LambdaLowTests
public import Idempotent_Ultrafilters.LambdaLowSentences
public import Idempotent_Ultrafilters.LambdaLowTransfer

/-! # Local coded disagreement without a global satisfaction assumption -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Henkin Tables

theorem coded_from_finite_tests : Derive .recursion queryTests codedQueries := by
  apply conserve (by simp) _ codedQueries_local Henkin.coded_from_finite_tests
  intro p hp
  simp only [queryTests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact lambdaList_local _
  · exact lambdaList_local _
  · exact lambdaList_local _
  · exact lambdaForm_local _

end Idempotent_Ultrafilters.Higher.Lambda.Low
