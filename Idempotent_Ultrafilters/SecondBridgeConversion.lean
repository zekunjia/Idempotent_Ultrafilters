module

public import Idempotent_Ultrafilters.SecondBridgeNatural
public import Idempotent_Ultrafilters.ProgramVectorPrimrec

/-! # The actual primitive recursive translations on natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump PRCode Nat.Partrec Encodable Denumerable
open Internal.Truth (Rel)

theorem from_std (B : Rel) (e x : ℕ) :
    Lists.stops B (standard.unary fromDiag e) x ↔ jump B e := by
  rw [from_eq,std_num,std_num,firstTag,identity B eval_copy,split_std,split_correct,
    std_indexNat,halts_specialize]
  rfl

theorem paired_std (B : Rel) (x : ℕ) :
    Lists.stops B (root standard) x ↔ Halts B Frame.pairedMachine.code x := by
  rw [root,std_num,std_num,secondTag,identity B eval_again,split_correct]

theorem to_std (B : Rel) (e x : ℕ) :
    jump B (standard.binary toDiag e x) ↔ Lists.stops B e x := by
  rw [to_eq standard_arithmetic]
  generalize standard.unary unDiag e = u
  generalize standard.right (standard.indexData e) = a
  dsimp only
  split
  · rename_i he
    rw [he,from_std]
  split
  · rename_i he
    rw [he,std_num,std_num,std_indexNat,std_indexNat,specialized,split_correct]
    exact halts_specialize ..
  split
  · rename_i he
    rw [he,std_num,std_num,std_indexNat,std_indexNat,specialized,split_correct]
    exact halts_specialize ..
  split
  · rename_i he
    rw [he,paired_std,std_num,std_indexNat]
    exact halts_specialize ..
  rw [std_num,std_indexNat,jump,halts_specialize,join_correct]

theorem prim1 (p : PRCode 1) : Primrec (standard.unary p) := by
  have h : ∀ i : Fin 1, Primrec fun x : ℕ => v1 x i := by
    intro i
    fin_cases i
    exact Primrec.id
  refine (p.primitive.comp (Primrec.vector_ofFn h)).of_eq ?_
  exact fun x => congrArg p.eval (funext (List.Vector.get_ofFn _))

theorem prim2 (p : PRCode 2) : Primrec₂ (standard.binary p) := by
  have h : ∀ i : Fin 2, Primrec fun x : ℕ × ℕ => v2 x.1 x.2 i := by
    intro i
    fin_cases i
    · exact Primrec.fst
    exact Primrec.snd
  change Primrec (fun x : ℕ × ℕ => standard.binary p x.1 x.2)
  refine (p.primitive.comp (Primrec.vector_ofFn h)).of_eq ?_
  exact fun x => congrArg p.eval (funext (List.Vector.get_ofFn _))

/-- One pair of primitive recursive programs handles both the zero-input
and the arbitrary-input convention, independently of the oracle. -/
theorem translates :
    Primrec (standard.unary fromDiag) ∧ Primrec₂ (standard.binary toDiag) ∧
    ∀ B e x, (Lists.stops B (standard.unary fromDiag e) x ↔ jump B e) ∧
      (jump B (standard.binary toDiag e x) ↔ Lists.stops B e x) :=
  ⟨prim1 _,prim2 _,fun B e x => ⟨from_std B e x,to_std B e x⟩⟩

end Idempotent_Ultrafilters.Higher.Second.Bridge
