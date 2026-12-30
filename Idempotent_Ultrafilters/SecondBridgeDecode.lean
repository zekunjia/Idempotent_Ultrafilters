module

public import Idempotent_Ultrafilters.SecondBridgeTags

/-! # Decoding the three disjoint classes of addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump PRCode Nat.Partrec Denumerable Encodable

theorem split_std (c : ℕ) : standard.codeNode 6 splitCode c = asList c := by
  rw [asList,Lists.convert,← std_codeComp,encode_ofNat]
  rfl

theorem split_injective : Function.Injective asList := by
  intro x y e
  rw [← split_std,← split_std] at e
  have b := congrArg (fun z => standard.right (standard.codeBody 6 z)) e
  simpa only [standard_arithmetic.codeBody_node,standard_arithmetic.right_pair] using b

theorem pair_std :
    standard.codeNode 6 (asList Frame.pairedMachine.code) secondTag = pairProgram := by
  rw [pairProgram,← std_codeComp,encode_ofNat]
  rfl

variable {A : Type} (M : Model A)

theorem from_eq (x : A) :
    M.unary fromDiag x = M.codeNode 6 (M.codeNode 6 (M.num splitCode) (M.indexNat x x))
      (M.num firstTag) := by
  unfold Model.unary fromDiag
  simp only [M.run_at2,M.run_num,M.run_get]
  rfl

noncomputable def root :=
  M.codeNode 6 (M.num (asList Frame.pairedMachine.code)) (M.num secondTag)

theorem root_eq {n : ℕ} (x : Fin n → A) : M.run pairRoot x = root M := by
  unfold pairRoot root
  rw [M.run_at2,M.run_num,M.run_num]
  rfl

theorem root_std : root standard = pairProgram := by
  rw [root,std_num,std_num,pair_std]

variable {M} (h : M.Arithmetic)
include h

theorem decode_from (e : A) : M.unary unDiag (M.unary fromDiag e) = e := by
  unfold unDiag Model.unary
  simp only [M.run_at1,show M.run fromDiag (v1 e) = M.unary fromDiag e from rfl]
  change M.left (M.indexData (M.right (M.codeBody 6 (M.left (M.codeBody 6 (M.unary fromDiag e)))))) = _
  rw [from_eq,h.codeBody_node,h.left_pair,h.codeBody_node,h.right_pair,
    h.indexData_spec,h.left_pair]

theorem right_from (e : A) :
    M.right (M.codeBody 6 (M.unary fromDiag e)) = M.num firstTag := by
  rw [from_eq,h.codeBody_node,h.right_pair]

theorem right_index (c a : A) :
    M.right (M.codeBody 6 (M.indexNat c a)) = M.num 3 := by
  rw [M.indexNat_eq,h.codeBody_node,h.right_pair]

theorem right_paired :
    M.right (M.codeBody 6 (root M)) = M.num secondTag := by
  rw [root,h.codeBody_node,h.right_pair]

end Idempotent_Ultrafilters.Higher.Second.Bridge
