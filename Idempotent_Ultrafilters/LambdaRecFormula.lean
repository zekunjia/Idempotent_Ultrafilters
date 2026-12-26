module

public import Idempotent_Ultrafilters.LambdaBetaGraph

/-! # Coding the defining equations of a primitive recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

/-- The code records the initial value, the transition at every index below
the requested length, and the claimed output at the final index. -/
def traceRec (C : Frame) (f g : C.Num → C.Num) (z n w b : C.Num) : Prop :=
  C.binary Beta.get_pr b C.zero = f z ∧
  (∀ i, C.LT i n → C.binary Beta.get_pr b (C.succ i) =
    g (C.pair z (C.pair i (C.binary Beta.get_pr b i)))) ∧
  C.binary Beta.get_pr b n = w

namespace DefFn

variable {C : Frame} {f g : C.Num → C.Num}

private theorem entry (a : C.DefFn f) (d : C.DefFn g) :
    C.DefFn fun x => C.binary Beta.get_pr (f x) (g x) := by
  simpa only [left_pair,right_pair] using (beta C).comp (a.pair d)

theorem traceRec (a : C.DefFn f) (d : C.DefFn g) :
    C.DefPred (fun x => ∃ b,
      C.traceRec f g (C.left (C.left x)) (C.right (C.left x)) (C.right x) b) := by
  apply DefPred.ex
  have l := left C
  have r := right C
  have z := l.comp (l.comp l)
  have n := r.comp (l.comp l)
  have w := r.comp l
  unfold Frame.traceRec
  refine ((r.entry (zero C)).eq (a.comp z)).and
    (DefPred.and ?_ ((r.entry n).eq w))
  apply DefPred.all
  have b := r.comp l
  exact (r.lt (n.comp l)).imp ((b.entry ((succ C).comp r)).eq
    (d.comp ((z.comp l).pair (r.pair (b.entry r)))))

end DefFn

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
