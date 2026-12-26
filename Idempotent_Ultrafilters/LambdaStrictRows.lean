module

public import Idempotent_Ultrafilters.LambdaConverted
public import Idempotent_Ultrafilters.LambdaCommonRows
public import Idempotent_Ultrafilters.ProgramConclusions

/-! # The positive comparison rows with strict three-sort syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

open Henkin PRCode

/-- All formulas share one fixed assignment of recursion programs. -/
noncomputable def present (p : Form Γ) := translate (p.expand language)

theorem legal (p : Form Γ) : Legal (present p) := translate_legal _

theorem search : Derive [] (present searchSentence) :=
  normalize (Vocabulary.search_low Vocabulary.labels_tree.toCore)

theorem arithmetic (c : SmallCtx Γ) {p : Form (R::Γ)} (a : Henkin.Arithmetic p) (u : Var Γ F) :
    Derive [] (present (close (.imp (free (.var u)) (disagreement (.var u) p)))) :=
  normalize (Vocabulary.arithmetic_low Vocabulary.labels_tree.toCore c a u)

theorem fixed (n : ℕ) : Derive [] (present (treeSentence n)) :=
  normalize (Vocabulary.fixed_low Vocabulary.labels_tree.toCore n)

theorem trees : Derive [present truthSets] (present boundedTreeUniform) :=
  normalize Conclusions.low_trees

theorem queries : Derive [] (present codedQueries) := normalize Conclusions.low_coded

theorem binary (c : SmallCtx Γ) (u : Var Γ F) {p : Form (N::Γ)} (a : Numerical p) :
    Derive [present (free (.var u))] (present (binaryCA p)) :=
  normalize (Vocabulary.binary_low Vocabulary.labels_tree.toCore u a c)

theorem induction (c : SmallCtx Γ) (u : Var Γ F) {p : Form (N::Γ)} (a : Numerical p) :
    Derive [present (free (.var u))] (present (inductionScheme p)) :=
  normalize (Vocabulary.induction_low Vocabulary.labels_tree.toCore u a c)

theorem sigma (c : SmallCtx Γ) {p : Form (N::N::Γ)} (a : QF p) :
    Derive [] (present (inductionScheme (.ex N p))) :=
  normalize (Vocabulary.sigma_low c language a)

end Idempotent_Ultrafilters.Higher.Lambda.Strict
