module

public import Idempotent_Ultrafilters.LambdaBareFlipBase
public import Idempotent_Ultrafilters.LambdaBareFusion

/-! # Two branches meeting the same tests and opposite beyond a prefix -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {C : Chain .recursion} [C.Selects] {A : C.Num → C.Num → Prop}

theorem Meets.flipAfter {k : C.Num} {x : Elem C R}
    (h : C.Meets (fun i p => A i (C.flipWord k p)) x) :
    C.Meets A (C.flipAfter k x) := by
  intro i
  obtain ⟨p,hp,a⟩ := h i
  exact ⟨C.flipWord k p,hp.flipWord k,a⟩

theorem Requirements.twins (d : C.Requirements A) (p : C.Num) :
    ∃ x y : Elem C R, C.Binary x ∧ C.Binary y ∧ C.Fits p x ∧ C.Fits p y ∧
      C.Meets A x ∧ C.Meets A y ∧
      ∀ m, apply C x (C.plus (C.succ (C.fst p)) m) = C.zero ↔
        apply C y (C.plus (C.succ (C.fst p)) m) ≠ C.zero := by
  let k := C.fst p
  obtain ⟨x,b,h,me⟩ := (d.inter (d.flipWord k)).meet p
  obtain ⟨a,g⟩ := meets_inter me
  refine ⟨x,C.flipAfter k x,b,b.flipAfter k,h,h.flipAfter,a,g.flipAfter,fun m => ?_⟩
  have e : C.Le k (C.plus (C.succ k) m) := (C.le_succ k).trans ⟨m,rfl⟩
  exact not_not.symm.trans (not_congr (C.flipAfter_tail x e)).symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
