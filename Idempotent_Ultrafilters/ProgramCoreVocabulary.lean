module

public import Idempotent_Ultrafilters.ProgramBasicTests

/-! # Separating the arithmetic symbols by finite examples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


namespace Vocabulary

def probe1 (f : ℕ → ℕ) : List ℕ := [f 0,f 1,f 2,f 3,f 4]

def probe2 (f : ℕ → ℕ → ℕ) : List ℕ := [f 1 0,f 0 1,f 2 3,f 3 2]

theorem split0 : Nat.unpair 0 = (0,0) := Nat.unpair_pair 0 0
theorem split1 : Nat.unpair 1 = (0,1) := Nat.unpair_pair 0 1
theorem split2 : Nat.unpair 2 = (1,0) := Nat.unpair_pair 1 0
theorem split3 : Nat.unpair 3 = (1,1) := Nat.unpair_pair 1 1
theorem split4 : Nat.unpair 4 = (0,2) := Nat.unpair_pair 0 2

theorem core1_distinct : (core1.map standard.unary).Nodup := by
  apply List.Nodup.of_map probe1
  have e : (core1.map standard.unary).map probe1 = [
      [1,2,3,4,5],[0,0,1,2,3],[1,0,0,0,0],[0,1,1,1,1],[0,0,1,1,0],[0,1,0,1,2]] := by
    simp only [core1,List.map_cons,List.map_nil,probe1]
    change [probe1 Nat.succ,probe1 standard.previous,probe1 standard.bar,probe1 standard.sign,
      probe1 standard.left,probe1 standard.right] = _
    simp only [probe1,std_previous,std_bar,std_sign,std_left,std_right,split0,split1,split2,split3,split4]
    decide
  rw [e]
  decide

theorem core2_distinct : (core2.map standard.binary).Nodup := by
  apply List.Nodup.of_map probe2
  have e : (core2.map standard.binary).map probe2 = [
      [1,1,5,5],[0,0,6,6],[1,0,0,1],[0,0,2,2],[1,1,3,3],[2,1,11,14],[0,0,0,1]] := by
    change [probe2 standard.plus,probe2 standard.times,probe2 standard.minus,
      probe2 standard.minimum,probe2 standard.maximum,probe2 standard.pair,probe2 standard.pick] = _
    simp only [probe2,std_plus,std_times,std_minus,std_min,std_max,std_pair,std_pick,split0,split1,split2,split3]
    decide
  rw [e]
  decide

def base : Vocabulary := ⟨core1,core2,core1_distinct,core2_distinct⟩

theorem base_core : base.Core := ⟨List.Subset.refl _,List.Subset.refl _⟩

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
