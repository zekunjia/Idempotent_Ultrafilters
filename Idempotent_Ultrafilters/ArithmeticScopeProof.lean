module

public import Idempotent_Ultrafilters.ArithmeticScopeLambda
public import Idempotent_Ultrafilters.LambdaSKResults

/-! # Uniform typed iteration using just the common recursion programs and satisfaction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row

open PRCode PRCode.Vocabulary

variable {p : Form [N,R,R]}

theorem statement_local (a : Arithmetic p) : Low.LocalForm (statement p) := by
  have sn : Small N := Or.inl rfl
  have sr : Small R := Or.inr (Or.inl rfl)
  exact ⟨sr,sr,⟨sn,trivial⟩,⟨sn,⟨⟨trivial,trivial⟩,trivial,trivial⟩⟩,
    sn,sn,Low.LocalForm.iff (p := lookup _ _ _) trivial ((Low.arithmetic_local a).subst _)⟩

theorem recursion {V : Vocabulary} (k : V.TreeOps) (a : Arithmetic p) :
    Bare [truthSets.expand V.expansion] ((statement p).expand V.expansion) := by
  have d := (from_tests a).expand V.expansion
  simp only [List.map_cons,List.map_nil] at d
  exact discharge (discharge d (lambda_base k.toWordOps)) (lambda_syntax k.toSyntaxOps)

theorem low (a : Arithmetic p) :
    Low.Derive .recursion [Conclusions.truth] ((statement p).expand language) := by
  apply Low.conserve (by simp) _ ((statement_local a).expand language) (recursion labels_tree a)
  exact fun _ m => List.mem_singleton.mp m ▸ Low.truthSets_local.expand language

/-- Number slot 0, then the preceding row and the original parameter.
The parameter may itself be a nonbinary function and may be applied at
indices that also consult the previous row. -/
theorem iteration (a : Arithmetic p) :
    Strict.Derive [Strict.present truthSets] (Strict.present (statement p)) ∧
      SK.Derive [SK.present truthSets] (SK.present (statement p)) :=
  ⟨Strict.normalize (low a), SK.compile (recursion labels_tree a)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row
