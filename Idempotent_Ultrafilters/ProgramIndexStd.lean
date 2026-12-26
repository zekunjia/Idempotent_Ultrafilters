module

public import Idempotent_Ultrafilters.ProgramIndex
public import Idempotent_Ultrafilters.NumericalIndex

/-! # Standard semantics of specialization and separation from small codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Encodable Denumerable Nat.Partrec Lambda.Henkin

theorem std_codeNode (k x y : ℕ) :
    standard.codeNode k x y = 4 * Nat.pair x y + k := by
  simp only [standard.codeNode_eq,std_pair,std_num,std_plus]
  omega

theorem std_codePair (x y : Code) :
    standard.codeNode 4 (encode x) (encode y) = encode (Code.pair x y) := by
  rw [std_codeNode,Code.encodeCode_eq,Code.encodeCode]
  omega

theorem std_codeComp (x y : Code) :
    standard.codeNode 6 (encode x) (encode y) = encode (Code.comp x y) := by
  rw [std_codeNode,Code.encodeCode_eq,Code.encodeCode]
  omega

theorem std_codeConst (a : ℕ) : standard.codeConst a = encode (Code.const a) := by
  induction a with
  | zero => exact standard.codeConst_zero
  | succ i ih =>
    rw [← std_succ i,standard.codeConst_succ,ih]
    exact std_codeComp .succ (Code.const i)

theorem std_indexNat (c a : ℕ) : standard.indexNat c a = Frame.indexNat c a := by
  rw [standard.indexNat_eq,std_codeConst]
  let z := ofNat Code c
  have e : c = encode z := by simp [z]
  conv_lhs => rw [e]
  change standard.codeNode 6 (standard.codeNode 6 (encode z) (standard.codeNode 4
    (encode (Code.const a)) (standard.codeNode 4 (encode Code.left) (encode Code.right))))
    (encode Code.right) = _
  rw [std_codePair,std_codePair,std_codeComp,std_codeComp]
  rfl

theorem std_indexData_spec (c a : ℕ) :
    standard.indexData (Frame.indexNat c a) = Nat.pair c a := by
  rw [← std_indexNat,standard_arithmetic.indexData_spec,std_pair]

theorem indexNat_large (c a : ℕ) : 1000 < Frame.indexNat c a := by
  have b (k x y : ℕ) : 4 * y + k ≤ standard.codeNode k x y := by
    rw [std_codeNode]
    have := Nat.right_le_pair x y
    omega
  rw [← std_indexNat,standard.indexNat_eq]
  let u := standard.codeNode 4 (standard.num 2) (standard.num 3)
  let v := standard.codeNode 4 (standard.codeConst a) u
  let w := standard.codeNode 6 c v
  have p : 4 * 3 + 4 ≤ u := b 4 2 3
  have q : 4 * u + 4 ≤ v := b 4 _ _
  have r : 4 * v + 6 ≤ w := b 6 _ _
  change 1000 < standard.codeNode 6 w 3
  rw [std_codeNode]
  have := Nat.left_le_pair w 3
  omega

end Idempotent_Ultrafilters.Higher.PRCode
