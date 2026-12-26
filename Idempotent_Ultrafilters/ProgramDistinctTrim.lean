module

public import Idempotent_Ultrafilters.ProgramDistinctTerm
public import Idempotent_Ultrafilters.ProgramDomainTests

/-! # Adding the assignment restriction program to the vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Internal SatLang Denumerable

theorem sample_clip : sample2 clip = [2,3,2,2] := by
  have v0 : vars 0 = [0,0] := by
    change vars (eqn (var 0) (var 0)) = _
    rw [vars_eqn,termVars_var]; rfl
  have v1 : vars 1 = [0,1] := by
    change vars (eqn (var 0) (var 1)) = _
    rw [vars_eqn,termVars_var,termVars_var]; rfl
  have v3 : vars 3 = [0,1] := by
    change vars (less (var 0) (var 1)) = _
    rw [vars_less,termVars_var,termVars_var]; rfl
  have d2 : ofNat (List ℕ) 2 = [0,0] := ofNat_encode ([0,0] : List ℕ)
  have d6 : ofNat (List ℕ) 6 = [1,0,0] := ofNat_encode ([1,0,0] : List ℕ)
  simp only [sample2,clip,v0,v1,v3,SatLang.pack,SatLang.read,decode0,d2,d6]
  decide

def trim2 := term2 ++ [trim]

theorem sample_trim : ([trim].map standard.binary).map sample2 = [[2,3,2,2]] := by
  change [sample2 standard.trim] = _
  rw [show standard.trim = clip from funext fun p => funext (std_trim p),sample_clip]

theorem trim2_distinct : (trim2.map standard.binary).Nodup := by
  apply List.Nodup.of_map sample2
  simp only [trim2,term2,List.map_append,sample_core2,sample_history2,sample_word2,sample_symbols2,
    sample_trim]
  decide

def clipped : Vocabulary := ⟨term1,trim2,term1_distinct,trim2_distinct⟩

theorem clipped_syntax : clipped.SyntaxOps :=
  term_extend (fun _ h => h) (fun _ h => List.mem_append_left _ h)

theorem clipped_trim : trim ∈ clipped.binary := by simp [clipped,trim2]

theorem clipped_ops : clipped.DomainOps := ⟨clipped_syntax, clipped_trim⟩

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
