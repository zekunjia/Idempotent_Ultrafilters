module

public import Idempotent_Ultrafilters.LambdaLowEraseBase
public import Idempotent_Ultrafilters.LambdaArRows
public import Idempotent_Ultrafilters.LambdaSearch
public import Idempotent_Ultrafilters.SatSentences

/-!
# Quantified sorts of the search, satisfaction and disagreement sentences

Locality is checked before instantiating a formula with a particular
numerical machine or tree code. The closure lemma treats every finite
list of low-sort parameters uniformly.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Henkin

variable {Γ : Ctx} {p q : Form Γ}

private theorem sn : Small N := Or.inl rfl
private theorem sr : Small R := Or.inr (Or.inl rfl)
private theorem sf : Small F := Or.inr (Or.inr rfl)

theorem LocalForm.iff (a : LocalForm p) (b : LocalForm q) : LocalForm (p.iff q) :=
  ⟨⟨a,b⟩,b,a⟩

theorem free_local (u : Term Γ F) : LocalForm (free u) := by
  simp only [free,Form.or,Form.neg,mem,greater,LocalForm,sn,sr,true_and]

theorem searchSentence_local : LocalForm searchSentence :=
  ⟨sf,free_local _,sf,sr,⟨sn,trivial⟩,trivial⟩

theorem disagreement_local (u : Term Γ F) {a : Form (R::Γ)} (h : LocalForm a) :
    LocalForm (disagreement u a) :=
  ⟨sr,⟨sn,trivial⟩,LocalForm.iff (p := mem u.wk (.var .zero)) trivial h,trivial⟩

theorem arithmetic_local (h : Henkin.Arithmetic p) : LocalForm p := by
  induction h with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩
  | all _ ih | ex _ ih => exact ⟨sn,ih⟩

theorem close_local (h : ∀ σ ∈ Γ, Small σ) (a : LocalForm p) : LocalForm (close p) := by
  induction Γ with
  | nil => exact a
  | cons σ Γ ih =>
    exact ih (p := .all σ p) (fun t ht => h t (List.mem_cons_of_mem _ ht))
      ⟨h σ (List.mem_cons_self ..),a⟩

theorem arithmetic_closed_local (h : ∀ σ ∈ Γ, Small σ) {a : Form (R::Γ)}
    (d : Henkin.Arithmetic a) (u : Term Γ F) :
    LocalForm (close (.imp (free u) (disagreement u a))) :=
  close_local h ⟨free_local _,disagreement_local _ (arithmetic_local d)⟩

theorem treeSentence_local (k : ℕ) : LocalForm (treeSentence k) :=
  ⟨sf,sr,free_local _,disagreement_local _ (arithmetic_local
    (evalAt_arithmetic k (.succ .zero) .zero .zero))⟩

theorem satisfies_local (b t : Term Γ R) : LocalForm (satisfies b t) := by
  simp only [satisfies,isSet,SatSyntax.check,SatSyntax.predTag,lookup,greater,Form.iff,Form.or,
    Form.neg,LocalForm,sn,true_and]

theorem truthSets_local : LocalForm truthSets := ⟨sr,sr,satisfies_local _ _⟩

theorem satisfied_local (b x : Term Γ R) (n : Term Γ N) : LocalForm (satisfied b x n) :=
  ⟨sr,satisfies_local _ _,trivial⟩

theorem codedQueries_local : LocalForm codedQueries :=
  ⟨sf,free_local _,sr,sn,trivial,disagreement_local _ (satisfied_local _ _ _)⟩

theorem uniform_local {a : Form [R,N,R,F]} (h : LocalForm a) :
    LocalForm (uniformSentence a) :=
  ⟨sf,sr,sn,free_local _,disagreement_local _ h⟩

theorem bounded_local (h : Term Γ N) (c x : Var Γ R) : LocalForm (VarTree.bounded h c x) := by
  simp only [VarTree.bounded,VarTree.atHeight,isSet,VarTree.node,FixedTree.leafAt,
    FixedTree.wordAt,greater,Form.iff,Form.or,Form.neg,LocalForm,sn,sr,true_and]

theorem boundedTreeUniform_local : LocalForm boundedTreeUniform :=
  uniform_local (bounded_local _ _ _)

end Idempotent_Ultrafilters.Higher.Lambda.Low
