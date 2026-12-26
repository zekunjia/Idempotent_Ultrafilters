module

public import Idempotent_Ultrafilters.SatTermsCourse
public import Idempotent_Ultrafilters.LambdaVarTreeEval

/-! # Removing the first step of a finite-tree address -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open FixedTree Internal.SatLang

/-- Save the first index on a path and rebuild the path without that step. -/
def splitOp (_ n : ℕ) (xs : List (ℕ × ℕ)) :=
  let p := (n-1).unpair.1
  let i := (n-1).unpair.2
  if p = 0 then (i,0) else ((xs.getI p).1, child (xs.getI p).2 i)

def parts := course splitOp 0

theorem parts_pr : Primrec parts := by
  refine (course_pr (op := splitOp) ?_).comp (Primrec.const 0) Primrec.id
  let a := Primrec.snd (α := ℕ) (β := ℕ × List (ℕ × ℕ))
  let t := Primrec.unpair.comp (Primrec.nat_sub.comp (Primrec.fst.comp a) (Primrec.const 1))
  let p := Primrec.fst.comp t
  let i := Primrec.snd.comp t
  let y := Primrec.list_getI.comp (Primrec.snd.comp a) p
  exact Primrec.ite (Primrec.eq.comp p (Primrec.const 0)) (i.pair (Primrec.const 0))
    ((Primrec.fst.comp y).pair (child_pr.comp (Primrec.snd.comp y) i))

theorem parts_child (p i : ℕ) : parts (child p i) =
    if p = 0 then (i,0) else ((parts p).1, child (parts p).2 i) := by
  have h : p < child p i := Nat.lt_succ_of_le (Nat.left_le_pair _ _)
  change splitOp 0 (child p i) _ = _
  simp only [splitOp,show (child p i - 1).unpair = (p,i) by simp [child],
    history_get splitOp 0 h]
  rfl

def head (p : ℕ) := (parts p).1
def tail (p : ℕ) := (parts p).2

theorem head_pr : Primrec head := Primrec.fst.comp parts_pr
theorem tail_pr : Primrec tail := Primrec.snd.comp parts_pr

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
