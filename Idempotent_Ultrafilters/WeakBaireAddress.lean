module

public import Idempotent_Ultrafilters.WeakBaireTemplates

/-! # Address of a unary query with a canonical assignment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal

variable {C : Frame false} (d : Weak C)

noncomputable def locate (p : PRCode 1) : PRCode 1 :=
  PRCode.pair.at2 p ((d.V.twoCode SatLang.clip_pr).at2 p
    ((d.V.twoCode writePr).at2 (PRCode.pair.at2 .zero .zero) (.get 0)))

theorem locate_eq (p : PRCode 1) (z : C.Num) :
    d.M.unary (d.locate p) z =
      C.pair (d.M.unary p z) (C.trim (d.M.unary p z) (C.single z)) := by
  unfold locate PRCode.Model.unary Frame.single Frame.put Frame.trim Frame.pair
  rw [d.M.run_at2,d.M.run_at2,d.M.run_at2,d.M.run_at2,d.M.run_zero,d.M.run_get,
    d.implements.as_pair d.core,d.implements.binary writePr,
    d.implements.binary SatLang.clip_pr,d.implements.zero]
  rfl

theorem locate_read (p : PRCode 1) (T : C.Real) (z : C.Num) :
    C.read T (d.M.unary (d.locate p) z) = C.zero ↔ named T (d.M.unary p z) z := by
  rw [locate_eq]
  rfl

def rowIndex : PRCode 1 := PRCode.left.at1 PRCode.left

def nextIndex : PRCode 1 := PRCode.succ.at1 rowIndex

theorem rowIndex_eq (i w : C.Num) :
    d.M.unary rowIndex (C.pair i w) = C.left i := by
  have u (x) : d.M.unary PRCode.left x = C.left x :=
    congrFun (d.implements.as_left d.core).symm x
  rw [rowIndex,PRCode.Model.unary,d.M.run_at1,u]
  change C.left (d.M.unary PRCode.left _) = _
  rw [u,left_pair]

theorem nextIndex_eq (i w : C.Num) :
    d.M.unary nextIndex (C.pair i w) = C.succ (C.left i) := by
  rw [nextIndex,PRCode.Model.unary,d.M.run_at1,d.M.unary_succ]
  exact (congrArg d.M.succ (d.rowIndex_eq i w)).trans
    (congrFun d.implements.succ.symm _)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
