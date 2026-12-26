module

public import Idempotent_Ultrafilters.ProgramDistinctCore
public import Idempotent_Ultrafilters.ProgramSyntaxTests

/-! # The vocabulary through assignment updates and term evaluation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Internal

def term1 := core1 ++ [len,tvar,tsucc]
def term2 := core2 ++ history2 ++ word2 ++ [tv,tadd,tmul,write]

theorem sample_symbols1 :
    (([len,tvar,tsucc].map standard.unary).map sample1) =
      [[2,1,2],[9,1,25],[11,7,27]] := by
  change [sample1 standard.len,sample1 standard.tvar,sample1 standard.tsucc] = _
  simp only [sample1,std_len,std_tvar,std_tsucc]
  decide

theorem sample_tv : sample2 standard.tv = [1,1,0,0] := by
  have base (s : ℕ) : standard.tv s 0 = SatLang.read s 0 := by
    exact (std_tv s (SatLang.var 0)).trans (SatLang.termVal_var s 0)
  have next : standard.tv 0 6 = 1 := by
    change standard.tv 0 (SatLang.succ (SatLang.var 0)) = _
    rw [std_tv,SatLang.termVal_succ,SatLang.termVal_var,SatLang.read,decode0]; rfl
  have endAt : standard.tv 3 2 = 0 := (std_tv 3 SatLang.zero).trans (SatLang.termVal_zero 3)
  rw [sample2,base,next,endAt,base]
  simp only [SatLang.read,decode3,decode1]
  decide

theorem sample_symbols2 :
    (([tv,tadd,tmul,write].map standard.binary).map sample2) =
      [[1,1,0,0],[147,1299,199,14],[148,1300,200,22],[2,43,50,2]] := by
  change [sample2 standard.tv,sample2 standard.tadd,sample2 standard.tmul,sample2 standard.write] = _
  rw [sample_tv]
  simp only [sample2,std_tadd,std_tmul,std_write,split0,split3,split1,SatLang.write,
    SatLang.slotSet,decode0,decode1]
  decide

theorem term1_distinct : (term1.map standard.unary).Nodup := by
  apply List.Nodup.of_map sample1
  simp only [term1,List.map_append,sample_core1,sample_symbols1]
  decide

theorem term2_distinct : (term2.map standard.binary).Nodup := by
  apply List.Nodup.of_map sample2
  simp only [term2,List.map_append,sample_core2,sample_history2,sample_word2,sample_symbols2]
  decide

def term : Vocabulary := ⟨term1,term2,term1_distinct,term2_distinct⟩

theorem term_ops : term.SyntaxOps := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩,?_,?_⟩
  all_goals simp only [term,term1,term2,List.subset_def,List.mem_append,List.mem_cons]
  all_goals aesop

theorem term_extend {V : Vocabulary} (a : term1 ⊆ V.unary) (b : term2 ⊆ V.binary) :
    V.SyntaxOps :=
  ⟨⟨⟨⟨List.Subset.trans term_ops.one a,List.Subset.trans term_ops.two b⟩,
    List.Subset.trans term_ops.history b⟩,a term_ops.length,
    List.Subset.trans term_ops.words b⟩,List.Subset.trans term_ops.constructors a,
    List.Subset.trans term_ops.operations b⟩

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
