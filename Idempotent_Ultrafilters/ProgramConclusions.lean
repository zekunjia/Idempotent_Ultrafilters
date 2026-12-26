module

public import Idempotent_Ultrafilters.ProgramQueryDerivation
public import Idempotent_Ultrafilters.ProgramSplitVocabulary
public import Idempotent_Ultrafilters.SatNegative

/-! # One recursion-only expansion for truth, variable heights and individual codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

/-- Truth, bounded tree evaluation and queries use the same implementations
of all shared symbols, even inside nonstandard deciding structures. -/
noncomputable def language : Expansion := Vocabulary.labels.expansion

namespace Conclusions

noncomputable def truth : Form [] := truthSets.expand language
noncomputable def bounded : Form [] := boundedTreeUniform.expand language
noncomputable def queries : Form [] := codedQueries.expand language

theorem unindexed : truth.Unindexed ∧ bounded.Unindexed ∧ queries.Unindexed :=
  ⟨truthSets.expand_unindexed _,boundedTreeUniform.expand_unindexed _,
    codedQueries.expand_unindexed _⟩

theorem meaning : (truth.holds () ↔ truthSets.holds ()) ∧
    (bounded.holds () ↔ boundedTreeUniform.holds ()) ∧
    (queries.holds () ↔ codedQueries.holds ()) :=
  ⟨truthSets.holds_expand _ (),boundedTreeUniform.holds_expand _ (),codedQueries.holds_expand _ ()⟩

theorem no_truth (full : Bool) : ¬ Proof full [] ((consequence truthSets).expand language)
    .recursion :=
  fun d => satisfaction_false ((consequence_iff _).mp
    (((consequence truthSets).holds_expand language ()).mp (sound d)))

theorem trees : Bare [truth] bounded := Vocabulary.tree_derivation Vocabulary.labels_tree

theorem coded : Bare [] queries := Vocabulary.query_derivation Vocabulary.labels_query

theorem low_no_truth :
    ¬ Low.Derive .recursion [] ((consequence truthSets).expand language) :=
  fun d => no_truth false d.toProves

theorem low_trees : Low.Derive .recursion [truth] bounded :=
  Vocabulary.tree_low Vocabulary.labels_tree

theorem low_coded : Low.Derive .recursion [] queries :=
  Vocabulary.query_low Vocabulary.labels_query

end Conclusions

end Idempotent_Ultrafilters.Higher.PRCode
