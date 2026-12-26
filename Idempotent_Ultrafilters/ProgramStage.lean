module

public import Idempotent_Ultrafilters.ProgramNumericalFrame

/-! # Stability of the two instruction generators under changes of vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

variable {U V : Vocabulary} {C : Frame false} {M : Model C.Num}
  (h : V.Implements C.toCarrier M) (k : V.TraceOps) (l : U.TraceOps)
  (a : M.Arithmetic)

private theorem compare_branch {α : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    {x y z w : α} (e : P ↔ Q) (u : x = y) (v : z = w) :
    (if P then x else z) = (if Q then y else w) := by
  by_cases b : P <;> simp [← e,b,u,v]

include h k l a in
theorem Implements.stage (same : U.twoCode Frame.indexNat_pr = V.twoCode Frame.indexNat_pr)
    (x : C.Num) :
    M.unary (U.diagonal Frame.stageTerm) x = C.calc (fun _ => x) Frame.stageTerm := by
  let D := l.toWordOps.frame a
  have hd : U.Implements D.toCarrier M := U.numeric_impl M
  have e : D.binary Frame.indexNat_pr = C.binary Frame.indexNat_pr := by
    rw [h.binary,hd.binary,same]
  have d (n : ℕ) : D.numeral n = C.numeral n :=
    (hd.as_num ..).trans (h.as_num ..).symm
  rw [U.run_diagonal]
  change D.calc (fun _ => x) Frame.stageTerm = _
  rw [show D.calc (fun _ => x) Frame.stageTerm = D.stageTrace x from
    Classical.choose_spec Frame.stage_uniform D x,
    show C.calc (fun _ => x) Frame.stageTerm = C.stageTrace x from
    Classical.choose_spec Frame.stage_uniform C x]
  simp only [Frame.stageTrace,Frame.emit]
  classical
  repeat' apply compare_branch
  all_goals simp only [Frame.left,Frame.right,Frame.traceOne,Frame.atStage,
    Frame.pair,Frame.tv,Frame.cell,Frame.refuse,Frame.traceTwo,Frame.put,
    Frame.oracle,Frame.trim,Frame.LT,Frame.traceEmpty,
    hd.as_left l.toCore,h.as_left k.toCore,hd.as_right l.toCore,h.as_right k.toCore,
    hd.as_pred l.toCore,h.as_pred k.toCore,hd.zero,h.zero,e,d,
    hd.as_sub l.toCore,h.as_sub k.toCore,hd.as_pair l.toCore,h.as_pair k.toCore,
    hd.as_tv l.toSyntaxOps,h.as_tv k.toSyntaxOps,hd.as_write l.toSyntaxOps,h.as_write k.toSyntaxOps,
    hd.as_trim l.toDomainOps,h.as_trim k.toDomainOps,
    hd.as_traceTwo l (b := 1) (.inr rfl),h.as_traceTwo k (b := 1) (.inr rfl),
    hd.as_traceTwo l (b := 0) (.inl rfl),h.as_traceTwo k (b := 0) (.inl rfl),
    hd.as_traceOne l (b := 1) (.inr rfl),h.as_traceOne k (b := 1) (.inr rfl),
    hd.as_traceOne l (b := 0) (.inl rfl),h.as_traceOne k (b := 0) (.inl rfl)]

include h k l in
theorem Implements.project (x : C.Num) :
    M.unary (U.diagonal (.prim (Frame.traceOne_pr 1) (.var 0))) x =
      C.calc (fun _ => x) (.prim (Frame.traceOne_pr 1) (.var 0)) := by
  rw [U.run_diagonal]
  exact congrFun (((U.numeric_impl M).as_traceOne l (b := 1) (.inr rfl)).trans
    (h.as_traceOne k (b := 1) (.inr rfl)).symm) x

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
