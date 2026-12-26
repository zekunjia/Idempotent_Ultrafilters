module

public import Idempotent_Ultrafilters.FcProgramClosed

/-! # Combinator disagreement over a complete finite library -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Henkin
open PRCode.Vocabulary (joint)

/-- Both derivations and the non-derivability statement use the same
library, including all subprograms of its numerical entry points. -/
theorem closed_recursion_disagreement :
    ∃ extra, let H := Programs.lines joint Programs.suite extra
             (∀ q ∈ H, q.holds emptyEnv) ∧
             BasicProof (truthSets :: H) boundedTreeUniform ∧ BasicProof H codedQueries ∧
             ∀ full rules, ¬ Proof full H (consequence truthSets) rules := by
  obtain ⟨extra,_,_,_,_,_,d,e,f⟩ := Programs.joint_closed
  exact ⟨extra,fun q m => (Programs.lines_scheme joint Programs.suite extra q m).sound,d,e,f⟩

end Idempotent_Ultrafilters.Higher.Fc
