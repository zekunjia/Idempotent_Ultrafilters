module

public import Idempotent_Ultrafilters.WeakDiagonalScan

/-! # Primitive recursive diagonal pairing at all internal indices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def diagPair : PRCode 2 := add.at2 (diagStart.at1 add) (.get 1)
def diagRight : PRCode 1 := sub.at2 (.get 0) (diagStart.at1 diagLevel)
def diagLeft : PRCode 1 := sub.at2 diagLevel diagRight

namespace Model

variable {A : Type} (M : Model A)

def diagPair := M.binary PRCode.diagPair
def diagRight := M.unary PRCode.diagRight
def diagLeft := M.unary PRCode.diagLeft

theorem diagPair_eq (i j : A) :
    M.diagPair i j = M.plus (M.diagStart (M.plus i j)) j := by
  unfold diagPair binary PRCode.diagPair
  rw [M.run_at2,M.run_at1,M.run_get]
  rfl

theorem diagRight_eq (x : A) :
    M.diagRight x = M.minus x (M.diagStart (M.diagLevel x)) := by
  unfold diagRight unary PRCode.diagRight
  rw [M.run_at2,M.run_at1,M.run_get]
  rfl

theorem diagLeft_eq (x : A) :
    M.diagLeft x = M.minus (M.diagLevel x) (M.diagRight x) := by
  unfold diagLeft unary PRCode.diagLeft
  rw [M.run_at2]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem diagLevel_pair (i j : A) : M.diagLevel (M.diagPair i j) = M.plus i j := by
  rw [M.diagPair_eq]
  apply h.diagLevel_unique (h.le_plus ..)
  rw [M.diagStart_succ,h.plus_lt_plus_left,h.lt_succ_iff]
  exact h.le_plus_right ..

theorem diagRight_pair (i j : A) : M.diagRight (M.diagPair i j) = j := by
  rw [M.diagRight_eq,h.diagLevel_pair,M.diagPair_eq,h.plus_minus_left]

theorem diagLeft_pair (i j : A) : M.diagLeft (M.diagPair i j) = i := by
  rw [M.diagLeft_eq,h.diagLevel_pair,h.diagRight_pair,h.plus_minus]

theorem diagUnpair_pair (i j : A) :
    M.diagLeft (M.diagPair i j) = i ∧ M.diagRight (M.diagPair i j) = j :=
  ⟨h.diagLeft_pair i j,h.diagRight_pair i j⟩

theorem diagPair_left_right (x : A) : M.diagPair (M.diagLeft x) (M.diagRight x) = x := by
  obtain ⟨a,b⟩ := h.diagLevel_bounds x
  have e : M.plus (M.diagStart (M.diagLevel x)) (M.diagRight x) = x := by
    rw [M.diagRight_eq,h.restore a]
  have l : M.Le (M.diagRight x) (M.diagLevel x) := by
    apply (h.plus_le_plus_left (M.diagStart (M.diagLevel x)) ..).mp
    rw [e]
    rwa [M.diagStart_succ,M.plus_succ,h.lt_succ_iff] at b
  rw [M.diagPair_eq,M.diagLeft_eq,h.plus_comm (M.minus ..) (M.diagRight x),h.restore l,e]

theorem diagPair_left_le (i j : A) : M.Le i (M.diagPair i j) := by
  rw [M.diagPair_eq]
  exact h.trans (h.le_plus ..) (h.trans (h.diagStart_lower _) (h.le_plus ..))

theorem diagPair_right_le (i j : A) : M.Le j (M.diagPair i j) := by
  rw [M.diagPair_eq]
  exact h.le_plus_right ..

theorem diagLeft_le (x : A) : M.Le (M.diagLeft x) x := by
  have e := h.diagPair_left_le (M.diagLeft x) (M.diagRight x)
  rwa [h.diagPair_left_right] at e

theorem diagRight_le (x : A) : M.Le (M.diagRight x) x := by
  have e := h.diagPair_right_le (M.diagLeft x) (M.diagRight x)
  rwa [h.diagPair_left_right] at e

end Arithmetic
end Model

end Idempotent_Ultrafilters.Higher.PRCode
