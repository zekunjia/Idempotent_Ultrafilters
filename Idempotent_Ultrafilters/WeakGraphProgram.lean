module

public import Idempotent_Ultrafilters.WeakGraphRecursion

/-!
# Defining each numerical program in the first-order language

All parameters may vary as functions of the input. A recursion uses a
coded trace for this particular parameter tuple. No uniform bound on the
size of the values or on the length of the computation is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

theorem program {n : ℕ} (p : PRCode n) (x : Fin n → C.Num → C.Num)
    (hx : ∀ i, C.DefFn (x i)) :
    C.DefFn fun z => d.M.run p (fun i => x i z) := by
  induction p with
  | zero => simp only [d.M.run_zero]; exact d.def_zero
  | succ => simp only [d.M.run_succ]; exact d.def_succ (hx 0)
  | get i => simp only [d.M.run_get]; exact hx i
  | comp p g ih jh =>
    simp only [d.M.run_comp]
    exact ih (fun i z => d.M.run (g i) (fun j => x j z)) fun i => jh i x hx
  | @prec n a g base step =>
    let tail := fun z (i : Fin n) => x i.succ z
    let f := fun z i => d.M.run (.prec a g) (Fin.cons i (tail z))
    let initial := fun z => d.M.run a (tail z)
    let next := fun z i y => d.M.run g (Fin.cons i (Fin.cons y (tail z)))
    have eq : (fun z => d.M.run (.prec a g) (fun i => x i z)) = fun z => f z (x 0 z) := by
      funext z
      exact congrArg (d.M.run (.prec a g)) (Fin.cons_self_tail (fun i => x i z)).symm
    rw [eq]
    refine d.recursion (a := initial) (g := next)
      (base (fun i => x i.succ) (fun i => hx i.succ)) (hx 0) ?_ f
      (fun z => d.captured (.run (.prec a g) (tail z)))
      (fun z => d.M.run_prec_zero a g (tail z)) (fun z i => d.M.run_prec_succ a g i (tail z))
    intro u v w hu hv hw
    apply step (fun j z => (show Fin (n+2) → C.Num from
      Fin.cons (v z) (Fin.cons (w z) (tail (u z)))) j)
    intro j
    cases j using Fin.cases with
    | zero => exact hv
    | succ j =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_succ, Fin.cons_zero]; exact hw
      | succ j =>
        simp only [Fin.cons_succ]
        exact (hx j.succ).comp hu

include d in
theorem graphs : Graphs C where
  successor := by rw [d.implements.succ]; exact d.def_succ (.id C)
  unary p := by
    rw [d.implements.unary]
    apply d.program (d.V.oneCode p) (fun i z => PRCode.v1 z i)
    intro i
    fin_cases i
    exact .id C
  paired p := by
    rw [d.implements.binary]
    apply d.program (d.V.twoCode p) (fun i z => PRCode.v2 (C.left z) (C.right z) i)
    intro i
    fin_cases i
    · exact .left C
    · exact .right C

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
