module

public import Idempotent_Ultrafilters.ProgramTrace
public import Idempotent_Ultrafilters.ProgramArithmeticHistoryStd
public import Idempotent_Ultrafilters.NumericalTrace

/-! # Correspondence with the list of signed queries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Encodable Denumerable Internal.Jump Lambda.Henkin

theorem std_traceOne (b i : ℕ) : standard.traceOne b i = encode ([(i,b)] : Trace) := by
  rw [standard.traceOne_eq,std_push,std_pair,std_num,std_zero,encode_list_cons]
  rfl

theorem std_traceTwo (b d i j : ℕ) :
    standard.traceTwo b d i j = encode ([(i,b),(j,d)] : Trace) := by
  rw [standard.traceTwo_eq,std_traceOne,std_push,std_pair,std_num,encode_list_cons]
  rfl

theorem trace_encoding (s : Trace) : encode s = encode (s.map encode) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,encode_list_cons,encode_list_cons,ih]
    rfl

theorem std_traceEntry (z : ℕ) :
    standard.traceEntry z = encode (Verification.entry z) := by
  rw [standard.traceEntry_eq,std_left,std_right,Verification.entry]
  generalize z.unpair.2 = i
  generalize z.unpair.1 = t
  suffices h : ∀ s : Trace, standard.entry (encode s) i = encode (s.getI i) by
    simpa only [encode_ofNat] using h (ofNat Trace t)
  intro s
  rw [trace_encoding,std_encode_entry]
  induction s generalizing i with
  | nil => rw [List.map_nil,List.getI_eq_getElem?_getD,List.getI_eq_getElem?_getD]; simp; rfl
  | cons x s ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

theorem std_traceKey (z : ℕ) : standard.traceKey z = (Verification.entry z).1 := by
  rw [standard.traceKey_eq,std_traceEntry,std_left]
  obtain ⟨i,b⟩ := Verification.entry z
  change (Nat.pair i b).unpair.1 = i
  rw [Nat.unpair_pair]

theorem std_markYes (z : ℕ) : standard.markYes z = Frame.markYes z := by
  rw [standard_arithmetic.markYes_eq,std_traceEntry,std_right,std_one,std_zero,Frame.markYes]
  obtain ⟨i,b⟩ := Verification.entry z
  rw [show encode (i,b) = Nat.pair i b from rfl,Nat.unpair_pair]
  split_ifs <;> rfl

theorem std_markRange (z : ℕ) : standard.markRange z = Frame.markRange z := by
  have h (t : ℕ) : standard.length history t = (ofNat Trace t).length := by
    have e := std_encode_length ((ofNat Trace t).map encode)
    rwa [← trace_encoding,encode_ofNat,List.length_map] at e
  rw [standard_arithmetic.markRange_eq,std_right,std_left,h,std_lt,std_zero,std_one,Frame.markRange]
  split_ifs <;> rfl

end Idempotent_Ultrafilters.Higher.PRCode
