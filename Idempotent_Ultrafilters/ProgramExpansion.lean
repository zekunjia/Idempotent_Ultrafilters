module

public import Idempotent_Ultrafilters.ProgramVocabulary
public import Idempotent_Ultrafilters.ProgramVectorStandard

/-! # Selected programs as a single uniform term expansion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda

namespace Vocabulary

noncomputable def expansion (V : Vocabulary) : Expansion where
  unary h := ⟨(V.oneCode h).compile,(V.oneCode h).compile_recOnly,fun _ i => by
    refine Eq.trans ?_ (congrFun (V.std_unary h) i)
    exact (V.oneCode h).compile_interp (v1 i)⟩
  binary h := ⟨(V.twoCode h).compile,(V.twoCode h).compile_recOnly,fun _ i j => by
    refine Eq.trans ?_ (congrFun (congrFun (V.std_binary h) i) j)
    exact (V.twoCode h).compile_interp (v2 i j)⟩

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
