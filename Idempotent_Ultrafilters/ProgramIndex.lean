module

public import Idempotent_Ultrafilters.ProgramArithmeticBits
public import Idempotent_Ultrafilters.ProgramCourse

/-! # Encoding and decoding machine specializations

The pairing and composition instructions encode a paired payload times
four, plus four and six respectively. A course-of-values program recovers
the numeral contained in the constant-function code. The only recursion
used to verify that inverse is numerical induction on the input numeral.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def codeNode (tag : ℕ) : PRCode 2 :=
  let d := add.at2 pair pair
  add.at2 (add.at2 d d) (num tag)

def codeBody (tag : ℕ) : PRCode 1 :=
  half.at1 (half.at1 (sub.at2 (.get 0) (num tag)))

def codeConst : PRCode 1 := .prec .zero ((codeNode 6).at2 (num 1) (.get 1))

def countComps : PRCode 3 :=
  ifEq (.get 1) .zero .zero
    (succ.at1 (entry.at2 (.get 2) (right.at1 ((codeBody 6).at1 (.get 1)))))

def readConst : PRCode 1 := (course countComps).at2 .zero (.get 0)

def indexNat : PRCode 2 :=
  let ident : PRCode 2 := (codeNode 4).at2 (num 2) (num 3)
  let arg := (codeNode 4).at2 (codeConst.at1 (.get 1)) ident
  (codeNode 6).at2 ((codeNode 6).at2 (.get 0) arg) (num 3)

def indexData : PRCode 1 :=
  let inner := (codeBody 6).at1 (left.at1 (codeBody 6))
  let arg := (codeBody 4).at1 (right.at1 inner)
  pair.at2 (left.at1 inner) (readConst.at1 (left.at1 arg))

namespace Model

variable {A : Type} (M : Model A)

def codeNode (tag : ℕ) := M.binary (PRCode.codeNode tag)
def codeBody (tag : ℕ) := M.unary (PRCode.codeBody tag)
def codeConst := M.unary PRCode.codeConst
def readConst := M.unary PRCode.readConst
def indexNat := M.binary PRCode.indexNat
def indexData := M.unary PRCode.indexData

theorem codeNode_eq (k : ℕ) (x y : A) :
    M.codeNode k x y =
      let d := M.plus (M.pair x y) (M.pair x y)
      M.plus (M.plus d d) (M.num k) := by
  unfold codeNode PRCode.codeNode binary
  simp only [M.run_at2,M.run_num]
  rfl

theorem codeBody_eq (k : ℕ) (i : A) :
    M.codeBody k i = M.half (M.half (M.minus i (M.num k))) := by
  unfold codeBody PRCode.codeBody unary
  simp only [M.run_at1,M.run_at2,M.run_get,M.run_num]
  rfl

theorem codeConst_zero : M.codeConst M.zero = M.zero :=
  (M.run_prec_zero .zero ((PRCode.codeNode 6).at2 (PRCode.num 1) (.get 1)) Fin.elim0).trans
    (M.run_zero _)

theorem codeConst_succ (i : A) :
    M.codeConst (M.succ i) = M.codeNode 6 M.one (M.codeConst i) := by
  refine (M.run_prec_succ .zero ((PRCode.codeNode 6).at2 (PRCode.num 1) (.get 1)) i Fin.elim0).trans ?_
  rw [M.run_at2,M.run_num,M.run_get]
  rfl

theorem readConst_eq (i : A) : M.readConst i = M.course countComps M.zero i := by
  unfold readConst PRCode.readConst unary
  rw [M.run_at2,M.run_get,M.run_zero]; rfl

theorem indexNat_eq (c a : A) : M.indexNat c a = M.codeNode 6
    (M.codeNode 6 c (M.codeNode 4 (M.codeConst a) (M.codeNode 4 (M.num 2) (M.num 3))))
    (M.num 3) := by
  unfold indexNat PRCode.indexNat binary
  simp only [M.run_at2,M.run_at1,M.run_num,M.run_get]
  rfl

theorem indexData_eq (z : A) : M.indexData z =
    let inner := M.codeBody 6 (M.left (M.codeBody 6 z))
    let arg := M.codeBody 4 (M.right inner)
    M.pair (M.left inner) (M.readConst (M.left arg)) := by
  unfold indexData PRCode.indexData unary
  simp only [M.run_at2,M.run_at1]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem codeBody_node (k : ℕ) (x y : A) :
    M.codeBody k (M.codeNode k x y) = M.pair x y := by
  rw [M.codeBody_eq,M.codeNode_eq]
  dsimp only
  rw [h.plus_minus,(h.double _).1,(h.double _).1]

theorem codeNode_lt (k : ℕ) (x y : A) : M.Lt y (M.codeNode (k+1) x y) := by
  rw [M.codeNode_eq,M.num_succ,M.plus_succ,h.lt_succ_iff]
  exact h.trans (h.pair_right_le ..) (h.trans (h.le_plus ..) (h.trans (h.le_plus ..) (h.le_plus ..)))

open scoped Classical in
theorem readConst_step (i : A) : M.readConst i =
    if i = M.zero then M.zero else
      M.succ (M.entry (M.table countComps M.zero i) (M.right (M.codeBody 6 i))) := by
  rw [M.readConst_eq,M.course_eq]
  unfold ternary countComps
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_zero,M.run_get,M.unary_succ]
  rfl

theorem readConst_codeConst (a : A) : M.readConst (M.codeConst a) = a := by
  refine h.induct (P := fun i => M.readConst (M.codeConst i) = i)
    (((Computed.id.unary PRCode.codeConst).unary PRCode.readConst).eq .id) ?_ ?_ a
  · rw [M.codeConst_zero,h.readConst_step,ite_eq_left rfl]
  intro i ih
  have lt := h.codeNode_lt 5 M.one (M.codeConst i)
  have z : M.codeNode 6 M.one (M.codeConst i) ≠ M.zero := fun e => lt (e.symm ▸ h.zero_le _)
  rw [M.codeConst_succ,h.readConst_step,ite_eq_right z,h.codeBody_node,h.right_pair,
    h.history_get _ _ lt,← M.readConst_eq,ih]

theorem indexData_spec (c a : A) : M.indexData (M.indexNat c a) = M.pair c a := by
  rw [M.indexData_eq,M.indexNat_eq]
  dsimp only
  rw [h.codeBody_node,h.left_pair,h.codeBody_node,h.left_pair,h.right_pair,
    h.codeBody_node,h.left_pair,h.readConst_codeConst]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
