module

public import Idempotent_Ultrafilters.LambdaCompileGraph
public import Idempotent_Ultrafilters.LambdaRecursiveProof

/-! # Unrolling the expanded tests for leaves and binary inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace TreeCode

open Chain FixedTree PRCode.Vocabulary

variable {C : Chain .recursion} {e : Assignment C.tower Γ}

theorem expanded_set (x : Term Γ R) :
    C.Holds e ((isSet x).expand language) ↔ C.labelsFrame.Bits (C.val e (x.expand language)) := by
  rw [isSet,Form.expand,holds_all,Frame.Bits,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [Form.expand,holds_eq,expanded_binary]
  simp only [Term.expand,Term.expand_wk,val_app,val_wk,Chain.val_succ]
  rfl

theorem expanded_gt (x y : Term Γ N) :
    C.Holds e ((greater x y).expand language) ↔
      C.labelsFrame.LT (C.val e (y.expand language)) (C.val e (x.expand language)) := by
  change C.Holds e ((Form.eq (.app (.app (.bin Primrec.nat_sub) x) y) .zero).expand
    language).neg ↔ _
  rw [holds_neg,Form.expand,holds_eq,expanded_binary]
  rfl

theorem expanded_word (x : Var Γ R) (s : Term Γ N) :
    C.Holds e ((wordAt x s).expand language) ↔
      C.labelsFrame.Along (C.val e (s.expand language)) (C.val e (.var x)) := by
  rw [wordAt,Form.expand,holds_all,Frame.Along,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [Form.expand,holds_imp,expanded_gt,expanded_unary,Form.expand,holds_eq,expanded_binary,
    Term.expand_wk,val_wk]
  rfl

theorem expanded_leaf (x : Var Γ R) (s : Term Γ N) :
    C.Holds e ((leafAt x s).expand language) ↔
      Accept C (C.val e (.var x)) (C.val e (s.expand language)) := by
  rw [leafAt,Form.expand,holds_ex,Accept,(embed_surjective C N).exists]
  apply exists_congr
  intro i
  rw [Form.expand,holds_and,expanded_gt,expanded_unary,expanded_word,expanded_binary,
    Term.expand_wk,val_wk]
  rfl

end TreeCode

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
