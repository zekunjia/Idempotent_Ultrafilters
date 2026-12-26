module

public import Idempotent_Ultrafilters.JumpFuel
public import Idempotent_Ultrafilters.NumericalGeneratorCore
public import Idempotent_Ultrafilters.NumericalIndex

/-! # Primitive recursive trace generators at internal indices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Encodable Denumerable
open Internal.Jump (index index_fuel index_primrec)
open Internal.Jump.Verification

theorem diagonal_pr (p : Pure) : Primrec fun n => p.val (fun _ => n) := by
  induction p with
  | var _ => exact Primrec.id
  | zero => exact Primrec.const 0
  | succ _ ih => exact Primrec.succ.comp ih
  | prim h _ ih => exact h.comp ih
  | bin h _ _ f g => exact h.comp f g

/-- The address is an actual specialization, not an independent oracle. -/
structure Compiler (p : Pure) where
  code : ℕ
  program : TraceGenerator p
  specialized : program.address = .bin indexNat_pr (.num code) (.var 0)

noncomputable def compileTrace (p : Pure) : Compiler p := Classical.choice (by
  obtain ⟨c,b,hb,e⟩ := index_fuel (diagonal_pr p)
  refine ⟨encode c,⟨.bin indexNat_pr (.num (encode c)) (.var 0),b,hb,?_⟩,rfl⟩
  intro a w
  simpa only [run,Nat.unpair_pair,Pure.val,Pure.val_num,indexNat,ofNat_encode] using e a w)

theorem Compiler.generate {p : Pure} (g : Compiler p) {indexed : Bool} (C : Frame indexed)
    (h : ∀ t ∈ g.program.tests, FiniteTest.Valid C.toCarrier t)
    (Y : C.Num → Prop) (a : C.Num) :
    C.jump Y step (C.binary indexNat_pr (C.numeral g.code) a) ↔
      ∃ w, C.jump Y traceTest (C.calc (fun _ => C.pair a w) p) := by
  have d := g.program.realize C h Y a
  rw [g.specialized,Carrier.calc,C.calc_num] at d
  exact d

/-- One ordinary program suffices in every numerical frame, with no
definability hypothesis on the oracle. -/
theorem generated {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : ℕ, ∀ (C : Frame) (Y : C.Num → Prop) (a : C.Num),
      C.jump Y step (C.binary indexNat_pr (C.numeral c) a) ↔
        ∃ w, C.jump Y traceTest (C.unary hf (C.pair a w)) := by
  let d := compileTrace (.prim hf (.var 0))
  exact ⟨d.code,fun C => d.generate C (d.program.indexed_valid C)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
