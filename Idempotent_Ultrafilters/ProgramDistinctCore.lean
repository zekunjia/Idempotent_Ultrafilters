module

public import Idempotent_Ultrafilters.ProgramDistinctWrite
public import Idempotent_Ultrafilters.ProgramWordTests
public import Idempotent_Ultrafilters.ProgramTermSyntax

/-!
# Finite signatures separating the extended numerical vocabulary

Testing standard interpretations at a few designated inputs is sufficient
to separate the symbols. Signatures are computed by group so further
extensions can reuse all the existing comparisons.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

def sample1 (f : ℕ → ℕ) : List ℕ := [f 3,f 1,f 5]
def sample2 (f : ℕ → ℕ → ℕ) : List ℕ := [f 3 0,f 0 6,f 3 2,f 1 0]

theorem sample_core1 : (core1.map standard.unary).map sample1 =
    [[4,2,6],[2,0,4],[0,0,0],[1,1,1],[1,0,1],[1,1,2]] := by
  change [sample1 Nat.succ,sample1 standard.previous,sample1 standard.bar,sample1 standard.sign,
    sample1 standard.left,sample1 standard.right] = _
  simp only [sample1,std_previous,std_bar,std_sign,std_left,std_right,split1,split3,
    show (5 : ℕ).unpair = (1,2) from Nat.unpair_pair 1 2]
  decide

theorem sample_core2 : (core2.map standard.binary).map sample2 =
    [[3,6,5,1],[0,0,6,0],[3,0,1,1],[0,0,2,0],[3,6,3,1],[12,36,14,2],[1,0,1,0]] := by
  change [sample2 standard.plus,sample2 standard.times,sample2 standard.minus,
    sample2 standard.minimum,sample2 standard.maximum,sample2 standard.pair,sample2 standard.pick] = _
  simp only [sample2,std_plus,std_times,std_minus,std_min,std_max,std_pair,std_pick,
    split3,split0,split1]
  decide

open Internal.SatLang Denumerable

theorem decode0 : ofNat (List ℕ) 0 = [] := ofNat_encode ([] : List ℕ)
theorem decode1 : ofNat (List ℕ) 1 = [0] := ofNat_encode ([0] : List ℕ)
theorem decode3 : ofNat (List ℕ) 3 = [1] := ofNat_encode ([1] : List ℕ)

theorem sample_history2 : (history2.map standard.binary).map sample2 =
    [[1,0,0,0],[1,5,4,1]] := by
  change [sample2 standard.entry,sample2 standard.put] = _
  simp only [sample2,std_entry,std_put,split0,split2,show (6 : ℕ).unpair = (2,0) from
    Nat.unpair_pair 2 0,Internal.SatLang.read,Internal.SatLang.write,slotSet,decode0,decode1,decode3]
  decide

theorem sample_word2 : (word2.map standard.binary).map sample2 =
    [[0,0,0,0],[2,0,0,1],[1,0,1,1],[0,3,2,0],[7,127,31,3]] := by
  change [sample2 standard.bit,sample2 standard.diff,sample2 standard.extendsB,
    sample2 standard.flip,sample2 standard.extend] = _
  simp only [sample2,std_bit,std_diff,std_extendsB,std_flip,std_extend]
  decide

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
