module

public import Idempotent_Ultrafilters.LambdaDefFn
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Expressing the one-predicate jump in the template language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

/-- Primitive recursive changes of argument are eliminated by quantifying
their unique graph outputs. The resulting expression ignores the base
predicate and reads the supplied predicate in its previous slot. -/
theorem jump_expression (C : Frame)
    (definable : ∀ {f : ℕ → ℕ} (h : Primrec f), C.DefFn (C.unary h))
    (p : Internal.Jump.Formula) :
    ∃ q : Internal.Truth.Expr, ∀ B Y z, C.run B Y q z ↔ C.jump Y p z := by
  induction p with
  | zero => exact ⟨.eq .arg (.num 0),fun _ _ _ => by simp [run,jump]⟩
  | read => exact ⟨.prev .arg,fun _ _ _ => by simp [run,jump]⟩
  | neg _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.neg q,fun B Y z => not_congr (hq B Y z)⟩
  | both _ _ ih jh =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := jh
    exact ⟨.conj q r,fun B Y z => and_congr (hq B Y z) (hr B Y z)⟩
  | ex _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.ex q,fun B Y z => exists_congr fun m => hq B Y (C.pair z m)⟩
  | pre _ hf _ ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := definable hf
    refine ⟨.ex (.conj r (.atArg (.right .arg) q)),fun B Y z => ?_⟩
    simp [run,jump,hq,hr]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
