module

public import Idempotent_Ultrafilters.ProgramDomainCongruence
public import Idempotent_Ultrafilters.ProgramClipLength

/-! # Restriction of assignment codes to the domain of a formula -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open scoped Classical

def trimSize : PRCode 1 :=
  succ.at1 ((weight freeCount).at2 (.get 0) succ)

def trimField : PRCode 2 :=
  let p : PRCode 2 := left.at1 (.get 0)
  let s : PRCode 2 := right.at1 (.get 0)
  choose.at3 (freeCount.at2 (.get 1) p) .zero (entry.at2 s (.get 1))

def trim : PRCode 2 :=
  (history.build trimField).at2 pair (trimSize.at1 (.get 0))

namespace Model

variable {A : Type} (M : Model A)

def trimSize := M.unary PRCode.trimSize
def trim := M.binary PRCode.trim

theorem trimSize_eq (p : A) :
    M.trimSize p = M.succ (M.weight PRCode.freeCount p (M.succ p)) := by
  unfold trimSize PRCode.trimSize unary
  rw [M.run_at1,M.unary_succ,M.run_at2,M.run_get,M.run_succ]
  rfl

theorem trim_eq (p s : A) :
    M.trim p s = M.build history trimField (M.pair p s) (M.trimSize p) := by
  unfold trim PRCode.trim binary
  rw [M.run_at2,M.run_at1,M.run_get]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem trimField_eq (p s i : A) : M.binary trimField (M.pair p s) i =
    if M.freeCount i p = M.zero then M.zero else M.entry s i := by
  unfold binary trimField
  simp only [M.run_at3,M.run_at2,M.run_at1,M.run_get,M.run_zero]
  change M.branch (M.freeCount i (M.left (M.pair p s))) M.zero
    (M.entry (M.right (M.pair p s)) i) = _
  rw [h.left_pair,h.right_pair,h.branch_iff]

theorem trim_length (p s : A) : M.length history (M.trim p s) = M.trimSize p := by
  rw [M.trim_eq,h.history_lists.length_build h (fun _ _ => trivial)]

theorem trim_entry {i p : A} (s : A) (ne : M.freeCount i p ≠ M.zero) :
    M.entry (M.trim p s) i = M.entry s i := by
  have hi : M.Lt i (M.trimSize p) := by
    rw [M.trimSize_eq,h.lt_succ_iff]
    exact h.weight_bound PRCode.freeCount ne _ ((h.lt_succ_iff ..).mpr (h.free_bound ne))
  change M.read history (M.trim _ _) _ = _
  rw [M.trim_eq,h.history_lists.read_build h (fun _ _ => trivial) hi,h.trimField_eq,ite_eq_right ne]

theorem trim_congr {p s t : A} (e : ∀ i, M.freeCount i p ≠ M.zero →
    M.entry s i = M.entry t i) : M.trim p s = M.trim p t := by
  apply h.history_lists.ext h
  · rw [h.trim_length,h.trim_length]
  intro i hi
  rw [h.trim_length] at hi
  rw [M.trim_eq,M.trim_eq,h.history_lists.read_build h (fun _ _ => trivial) hi,
    h.history_lists.read_build h (fun _ _ => trivial) hi,h.trimField_eq,h.trimField_eq]
  split
  · rfl
  · exact e i ‹_›

theorem trim_sub {p q : A} (s : A) (e : ∀ i, M.freeCount i p ≠ M.zero →
    M.freeCount i q ≠ M.zero) : M.trim p (M.trim q s) = M.trim p s :=
  h.trim_congr fun i ne => h.trim_entry s (e i ne)

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
