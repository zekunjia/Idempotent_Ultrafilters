module

public import Idempotent_Ultrafilters.ProgramCourse
public import Idempotent_Ultrafilters.ProgramArithmeticHistoryStd

/-! # Numerical tables and ordinary lists in the standard interpretation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Encodable

theorem std_table (op : PRCode 3) (s n : ℕ) :
    standard.table op s n = encode ((List.range n).map (standard.course op s)) := by
  have h := standard_arithmetic
  apply h.history_lists.ext h
  · rw [h.table_length,std_encode_length,List.length_map,List.length_range]
  intro i hi
  rw [h.table_length] at hi
  change standard.entry _ _ = standard.entry _ _
  rw [h.history_get _ _ hi,std_encode_entry,
    List.getI_eq_getElem _ (by simpa using (std_lt ..).mp hi)]
  simp

theorem std_course (op : PRCode 3) {g : ℕ → ℕ → List ℕ → ℕ}
    (e : ∀ s i a, standard.ternary op s i (encode a) = g s i a) (s n : ℕ) :
    standard.course op s n = Internal.SatLang.course g s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [standard.course_eq,std_table,e]
    change _ = g s n (Internal.SatLang.history g s n)
    rw [Internal.SatLang.history_eq]
    exact congrArg (g s n) (List.map_congr_left fun i hi => ih i (List.mem_range.mp hi))

end Idempotent_Ultrafilters.Higher.PRCode
