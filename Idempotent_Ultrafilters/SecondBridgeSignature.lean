module

public import Idempotent_Ultrafilters.SecondBridgeVocabulary
public import Idempotent_Ultrafilters.SecondBridgeConversion
public import Idempotent_Ultrafilters.SecondOracleCalibration
public import Idempotent_Ultrafilters.SecondProgramLibrary

/-! # The finite interface used by the two list-jump sentences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Programs
open PRCode (Model standard standard_arithmetic std_pair std_left std_right Vocabulary
  std_markRange std_markYes std_traceKey)
open Fc.Programs (Head Checked Valid alphabet selected)

noncomputable def checks := System.tests ++ Frame.pairedMachine.program.tests

def slots : List Head := [
  .binary Primrec₂.natPair, .binary Frame.indexNat_pr,
  .unary (Primrec.fst.comp Primrec.unpair), .unary (Primrec.snd.comp Primrec.unpair),
  .unary Frame.markRange_pr, .unary Frame.markYes_pr, .unary Frame.traceKey_pr]

noncomputable def heads : List Head :=
  slots ++ alphabet checks ++ formHeads Oracle.comparison

noncomputable def names := reserved heads

structure Sound (S : System) (M : Model S.Num) : Prop where
  arith : M.Arithmetic
  zero : S.zero = M.zero
  succ : S.succ = M.succ
  pair : S.pair = M.pair
  left : S.left = M.left
  right : S.right = M.right
  index : S.bin Frame.indexNat_pr = M.indexNat
  inside : S.un Frame.markRange_pr = M.markRange
  yes : S.un Frame.markYes_pr = M.markYes
  key : S.un Frame.traceKey_pr = M.traceKey
  calls : ∀ {n} (p : PRCode n) (x : Fin n → S.Num), (ops names S).app p x = M.run p x

theorem natural_sound (D : Set (Set ℕ)) : Sound (System.onNaturals D) standard where
  arith := standard_arithmetic
  zero := rfl
  succ := rfl
  pair := (funext fun i => funext (std_pair i)).symm
  left := (funext std_left).symm
  right := (funext std_right).symm
  index := Vocabulary.std_address.symm
  inside := (funext std_markRange).symm
  yes := (funext std_markYes).symm
  key := (funext std_traceKey).symm
  calls p x := (nat_maps names D).app p x

variable {S : System} (h : S.Base) (d : Checked vocabulary (ops names S) heads)

include h d in
theorem valid_checks : ∀ p ∈ checks, FiniteTest.Valid S.carrier p := by
  have e : Checked vocabulary (ops names S) (alphabet checks) := by
    intro r m
    apply d
    apply Or.imp_right _ m
    intro u
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp u
    exact List.mem_map.mpr ⟨t,List.mem_append_left _ (List.mem_append_right _ mt),rfl⟩
  have b : (Valid.model e.valid).Arithmetic :=
    arithmetic_rewire (R := names) (U := selected vocabulary (ops names S)) e.valid h
  exact e.transfer S.carrier b all_tests

include h in
theorem formally_sound : Sound S (Valid.model d.valid) := by
  have m : slots ⊆ heads := fun _ u => List.mem_append_left _ (List.mem_append_left _ u)
  have one {f} (p : Primrec f) (e : Head.unary p ∈ slots) :
      S.un p = (Fc.Programs.selected vocabulary (ops names S)).unary p :=
    funext fun x => d (Head.unary p).line (.inr (List.mem_map_of_mem (m e))) (PRCode.v1 x)
  have two {f} (p : Primrec₂ f) (e : Head.binary p ∈ slots) :
      S.bin p = (Fc.Programs.selected vocabulary (ops names S)).binary p :=
    funext fun x => funext fun y =>
      d (Head.binary p).line (.inr (List.mem_map_of_mem (m e))) (PRCode.v2 x y)
  have a := d.implements S.carrier
  exact ⟨arithmetic_rewire (R := names) (U := selected vocabulary (ops names S)) d.valid h,
    rfl,rfl,(two _ (by simp [slots])).trans (a.as_pair traceOps.toCore),
    (one _ (by simp [slots])).trans (a.as_left traceOps.toCore),
    (one _ (by simp [slots])).trans (a.as_right traceOps.toCore),
    (two _ (by simp [slots])).trans (impl_index a),
    (one _ (by simp [slots])).trans (a.as_markRange traceOps),
    (one _ (by simp [slots])).trans (a.as_markYes traceOps),
    (one _ (by simp [slots])).trans (a.as_traceKey traceOps),fun _ _ => rfl⟩

end Idempotent_Ultrafilters.Higher.Second.Bridge
