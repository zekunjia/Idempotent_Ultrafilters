module

public import Idempotent_Ultrafilters.SecondBridgeVocabulary

/-! # Numerical programs separating a trace into positive and negative lists

For each sign, keep matching slots at their original positions and fill
every gap with the first matching key. If there are no such keys, use
the empty list. This convention introduces no new oracle tests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open PRCode

def signTest : Bool → PRCode 2
  | true => markYes.at1 pair
  | false => bar.at1 (markYes.at1 pair)

def firstSlot (b : Bool) : PRCode 1 :=
  (find (signTest b)).at2 (.get 0) history.length

def chosenKey (b : Bool) : PRCode 2 :=
  traceKey.at1 (pair.at2 (.get 0)
    (choose.at3 (signTest b) (.get 1) ((firstSlot b).at1 (.get 0))))

def part (b : Bool) : PRCode 1 :=
  ifEq (firstSlot b) history.length .zero
    ((history.build (chosenKey b)).at2 (.get 0) history.length)

variable {A : Type} (M : Model A)

theorem positive (t i : A) :
    M.binary (signTest true) t i = M.markYes (M.pair t i) := by
  rw [signTest,Model.binary,M.run_at1]
  rfl

theorem negative (t i : A) :
    M.binary (signTest false) t i = M.bar (M.markYes (M.pair t i)) := by
  rw [signTest,Model.binary,M.run_at1,M.run_at1]
  rfl

theorem first_eq (b : Bool) (t : A) :
    M.unary (firstSlot b) t = M.find (signTest b) t (M.length history t) := by
  rw [firstSlot,Model.unary,M.run_at2,M.run_get]
  rfl

theorem chosen_eq (b : Bool) (t i : A) :
    M.binary (chosenKey b) t i =
      M.traceKey (M.pair t (M.branch (M.binary (signTest b) t i) i (M.unary (firstSlot b) t))) := by
  rw [chosenKey,Model.binary,M.run_at1,M.run_at2,M.run_at3,M.run_at1,
    M.run_get,M.run_get]
  rfl

open scoped Classical in
theorem part_eq (h : M.Arithmetic) (b : Bool) (t : A) :
    M.unary (part b) t =
    if M.unary (firstSlot b) t = M.length history t then M.zero
    else M.build history (chosenKey b) t (M.length history t) := by
  rw [part,Model.unary,h.run_ifEq,M.run_zero,M.run_at2,M.run_get]
  rfl

end Idempotent_Ultrafilters.Higher.Second.Bridge
