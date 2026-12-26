module

public import Idempotent_Ultrafilters.ProgramArithmeticHistory
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Idempotent_Ultrafilters.SatTerms
public import Idempotent_Ultrafilters.SatWrite

/-! # Standard numerical lists: encoding, construction, lookup and update -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Encodable Denumerable

theorem std_push (x y : ℕ) : standard.push history x y = Nat.pair x y + 1 := by
  rw [standard.hist_push,std_pair,std_succ]

theorem std_encode_cons (x : ℕ) (s : List ℕ) :
    encode (x :: s) = standard.push history x (encode s) := by
  rw [std_push,encode_list_cons]; rfl

theorem std_encode_length (s : List ℕ) :
    standard.length history (encode s) = s.length := by
  have h := standard_arithmetic
  induction s with
  | nil => exact h.history_lists.length_zero h
  | cons a s ih =>
    rw [std_encode_cons,h.history_lists.length_push h trivial,ih,std_succ,List.length_cons]

theorem std_encode_entry (s : List ℕ) (i : ℕ) :
    standard.entry (encode s) i = s.getI i := by
  have h := standard_arithmetic
  change standard.read history (encode s) i = _
  induction s generalizing i with
  | nil =>
    rw [h.history_lists.outside h (by rw [std_encode_length]; exact h.zero_le _)]
    rw [List.getI_eq_getElem?_getD,List.getElem?_eq_none (by simp)]; rfl
  | cons a s ih =>
    rw [std_encode_cons]
    cases i with
    | zero =>
      rw [standard.read_eq,← std_zero,standard.skip_zero,h.history_lists.head_push trivial]
      rfl
    | succ n =>
      rw [← std_succ,h.history_lists.read_push h trivial,ih]
      rfl

theorem std_history_length (x : ℕ) :
    standard.length history x = (ofNat (List ℕ) x).length := by
  simpa only [encode_ofNat] using std_encode_length (ofNat (List ℕ) x)

theorem std_entry (x i : ℕ) : standard.entry x i = Internal.SatLang.read x i := by
  simpa only [encode_ofNat,Internal.SatLang.read] using std_encode_entry (ofNat (List ℕ) x) i

theorem std_build (p : PRCode 2) (x k : ℕ) :
    standard.build history p x k = encode ((List.range k).map (standard.binary p x)) := by
  have h := standard_arithmetic
  apply h.history_lists.ext h
  · rw [h.history_lists.length_build h (fun _ _ => trivial),std_encode_length,List.length_map,
      List.length_range]
  intro i a
  rw [h.history_lists.length_build h (fun _ _ => trivial)] at a
  rw [h.history_lists.read_build h (fun _ _ => trivial) a]
  have b := (std_lt ..).mp a
  change _ = standard.entry _ _
  rw [std_encode_entry,List.getI_eq_getElem _ (by simpa using b)]
  simp

theorem std_tri (x : ℕ) : standard.tri x = (List.range x).sum := by
  induction x with
  | zero => exact standard.tri_zero
  | succ n ih =>
    rw [← std_succ,standard.tri_succ,std_plus,ih,std_succ,List.range_succ,List.sum_append]
    simp

theorem std_put_pair (x i y : ℕ) :
    standard.put x (Nat.pair i y) = Internal.SatLang.write x i y := by
  have h := standard_arithmetic
  apply h.history_lists.ext h
  · rw [← std_pair,h.put_eq,h.history_lists.length_build h (fun _ _ => trivial),
      std_succ,std_plus,std_tri,std_history_length,Internal.SatLang.write,Internal.SatLang.pack,
      std_encode_length,List.length_map,List.length_range,Internal.SatLang.slotSet,List.sum_cons]
  intro j _
  change standard.entry _ _ = standard.entry _ _
  rw [std_entry (Internal.SatLang.write x i y) j]
  unfold Internal.SatLang.read
  rw [Internal.SatLang.get_write]
  split
  · subst j; rw [← std_pair,h.hist_eq]
  · rw [← std_pair,h.hist_ne _ _ _ ‹_›,std_entry]; rfl

theorem std_put (x p : ℕ) :
    standard.put x p = Internal.SatLang.write x p.unpair.1 p.unpair.2 := by
  simpa only [Nat.pair_unpair] using std_put_pair x p.unpair.1 p.unpair.2

end Idempotent_Ultrafilters.Higher.PRCode
