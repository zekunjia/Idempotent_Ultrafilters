module

public import Idempotent_Ultrafilters.LambdaLowTransfer
public import Idempotent_Ultrafilters.LambdaLowSentences
public import Idempotent_Ultrafilters.SatNegative

/-! # The six consequences using only the three low sorts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

private theorem sentence {q : Form []} (h : LocalForm q) (d : Proves [] q) :
    Derive .indexed [] q :=
  conserve (by simp) (by simp) h d

theorem search : Derive .indexed [] searchSentence :=
  sentence searchSentence_local free_implies_search

theorem arithmetic (h : ∀ t ∈ Γ, Small t) {p : Form (R::Γ)} (a : Henkin.Arithmetic p)
    (u : Term Γ F) : Derive .indexed [] (close (.imp (free u) (disagreement u p))) :=
  sentence (arithmetic_closed_local h a u) (a.closed u)

theorem trees (k : ℕ) : Derive .indexed [] (treeSentence k) :=
  sentence (treeSentence_local k) (finite_trees k)

theorem coded : Derive .indexed [] codedQueries :=
  sentence codedQueries_local coded_queries

theorem bounded : Derive .indexed [truthSets] boundedTreeUniform := by
  refine conserve (by simp) ?_ boundedTreeUniform_local trees_from_satisfaction
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact truthSets_local

theorem no_satisfaction : ¬ Derive .indexed [] (consequence truthSets) :=
  fun d => Henkin.no_satisfaction false d.toProves

theorem no_sufficient {p : Form []} (d : Derive .indexed [] (.imp p truthSets)) :
    ¬ Derive .indexed [] (consequence p) :=
  fun g => Henkin.no_sufficient d.toProves g.toProves

end Idempotent_Ultrafilters.Higher.Lambda.Low
