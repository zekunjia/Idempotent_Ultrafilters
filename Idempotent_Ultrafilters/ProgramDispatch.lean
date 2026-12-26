module

public import Idempotent_Ultrafilters.ProgramRoute
public import Idempotent_Ultrafilters.ProgramStage
public import Idempotent_Ultrafilters.ProgramMachineStandard

/-! # Primitive recursive dispatch of successful evaluations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


def payload : PRCode 2 :=
  pair.at2 (.get 0) (left.at1 (right.at1 (.get 1)))

def enough (fuel raw : PRCode 1) : PRCode 2 :=
  ifEq (right.at1 (right.at1 (.get 1))) (fuel.at1 payload) one (raw.at1 (.get 1))

def answer (flag value : PRCode 1) : PRCode 2 :=
  ifEq (flag.at1 (.get 1)) .zero .zero (value.at1 payload)

namespace Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
open scoped Classical
include h

theorem enough_eq (b d : PRCode 1) (a n u : A) :
    M.binary (enough b d) a (M.pair n u) =
      if M.right u = M.unary b (M.pair a (M.left u))
      then M.one else M.unary d (M.pair n u) := by
  unfold binary enough payload
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_one]
  change (if M.right (M.right (M.pair n u)) =
      M.unary b (M.pair a (M.left (M.right (M.pair n u))))
    then M.one else M.unary d (M.pair n u)) = _
  rw [h.right_pair]

theorem answer_eq (s v : PRCode 1) (a n u : A) :
    M.binary (answer s v) a (M.pair n u) =
      if M.unary s (M.pair n u) = M.zero then M.zero
      else M.unary v (M.pair a (M.left u)) := by
  unfold binary answer payload
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_zero]
  change (if M.unary s (M.pair n u) = M.zero then M.zero
    else M.unary v (M.pair a (M.left (M.right (M.pair n u))))) = _
  rw [h.right_pair]

end Model.Arithmetic

open Lambda Lambda.Henkin

namespace Vocabulary

variable (U : Vocabulary) {p : Pure} (g : Frame.Compiler p)

noncomputable def detect (d : PRCode 1) : PRCode 1 :=
  route g.code (enough (U.oneCode g.program.pr) d) d

noncomputable def report (s d : PRCode 1) : PRCode 1 :=
  route g.code (answer s (U.diagonal p)) d

theorem std_detect {d : PRCode 1} (old : standard.unary d = Frame.stopped) :
    standard.unary (U.detect g d) = Frame.stopped := by
  apply std_route old
  intro a u
  rw [← std_pair,standard_arithmetic.enough_eq,std_right,std_left,std_pair,std_pair,
    U.std_unary,old,std_one]
  split
  · rename_i e
    have k := generator_total g a u.unpair.1
    rw [← e,Nat.pair_unpair] at k
    exact k.symm
  · rfl

theorem std_report {s d : PRCode 1} (ok : standard.unary s = Frame.stopped)
    (old : standard.unary d = Frame.output) :
    standard.unary (U.report g s d) = Frame.output := by
  apply std_route old
  intro a u
  rw [← std_pair,standard_arithmetic.answer_eq,std_left,std_pair,std_pair,
    ok,std_zero,U.std_diagonal]
  split
  · rename_i e
    unfold Frame.stopped at e
    split at e
    · rename_i r
      rw [Frame.output,r]
      rfl
    contradiction
  · rename_i e
    exact (generator_sound g a u e).symm

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
