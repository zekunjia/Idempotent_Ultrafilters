module

public import Idempotent_Ultrafilters.SecondBridgeDecode

/-! # Compiler equations at every internal input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump PRCode Nat.Partrec
open scoped Classical

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem to_eq (e x : A) : M.binary toDiag e x =
    let u := M.unary unDiag e
    let a := M.right (M.indexData e)
    let c := fun k => M.indexNat (M.num k) a
    if e = M.unary fromDiag u then u
    else if e = c (asList Frame.projector.code) then c Frame.projector.code
    else if e = c (asList Frame.stageMachine.code) then c Frame.stageMachine.code
    else if e = root M then M.indexNat (M.num Frame.pairedMachine.code) x
    else M.indexNat (M.codeNode 6 (M.num joinCode) e) x := by
  unfold Model.binary toDiag
  simp only [h.run_ifEq,root_eq,M.run_get,M.run_num,M.run_at2,M.run_at1]
  rfl

theorem to_from (e x : A) : M.binary toDiag (M.unary fromDiag e) x = e := by
  rw [to_eq h]
  simp only [decode_from h,ite_true]

theorem index_not_from (c a e : A) : M.indexNat c a ≠ M.unary fromDiag e := by
  intro b
  have d := congrArg (fun z => M.right (M.codeBody 6 z)) b
  rw [right_from h,right_index h] at d
  exact tags.2.1 (h.num_injective d.symm)

theorem root_not_from (e : A) : root M ≠ M.unary fromDiag e := by
  intro b
  have d := congrArg (fun z => M.right (M.codeBody 6 z)) b
  rw [right_from h,right_paired h] at d
  exact tags.1 (h.num_injective d.symm)

theorem root_not_index (c a : A) : root M ≠ M.indexNat c a := by
  intro b
  have d := congrArg (fun z => M.right (M.codeBody 6 z)) b
  rw [right_index h,right_paired h] at d
  exact tags.2.2 (h.num_injective d)

theorem to_project (a x : A) :
    M.binary toDiag (M.indexNat (M.num (asList Frame.projector.code)) a) x =
      M.indexNat (M.num Frame.projector.code) a := by
  rw [to_eq h]
  simp only [index_not_from h,h.indexData_spec,h.right_pair,ite_false,ite_true]

theorem to_stage (a x : A) :
    M.binary toDiag (M.indexNat (M.num (asList Frame.stageMachine.code)) a) x =
      M.indexNat (M.num Frame.stageMachine.code) a := by
  have ne : M.indexNat (M.num (asList Frame.stageMachine.code)) a ≠
      M.indexNat (M.num (asList Frame.projector.code)) a := by
    intro e
    have v := congrArg (fun z => M.left (M.indexData z)) e
    simp only [h.indexData_spec,h.left_pair] at v
    exact generators_distinct (split_injective (h.num_injective v.symm))
  rw [to_eq h]
  simp only [index_not_from h,h.indexData_spec,h.right_pair,ne,ite_false,ite_true]

theorem to_paired (x : A) : M.binary toDiag (root M) x =
    M.indexNat (M.num Frame.pairedMachine.code) x := by
  rw [to_eq h]
  simp only [root_not_from h,root_not_index h,ite_false,ite_true]

end Idempotent_Ultrafilters.Higher.Second.Bridge
