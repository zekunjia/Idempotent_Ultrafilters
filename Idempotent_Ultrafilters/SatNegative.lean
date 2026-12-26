module

public import Idempotent_Ultrafilters.SatSyntax
public import Idempotent_Ultrafilters.SatEquivalence
public import Idempotent_Ultrafilters.LambdaCountermodel
public import Idempotent_Ultrafilters.LambdaCompleteness

/-! # Failure of compositional truth in the arithmetic structure -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

def existence : Form [] := .ex F (free (.var .zero))

theorem sat_equivalence : Proves [] (.imp existence (truthSets.iff truth)) := by
  apply complete
  intro D a _
  rw [Chain.holds_imp,existence,Chain.holds_ex,Chain.holds_iff,
    Chain.holds_truthSets,Chain.holds_truth]
  rintro ⟨v,h⟩
  exact Frame.satAll_iff (Chain.free_of_holds h).frameFree.toProjects

theorem satisfaction_false : ¬ truthSets.holds () := by
  have a := sound sat_equivalence
  have b : existence.holds () := has_free
  exact fun h => truth_false (((Form.holds_iff _ _ _).mp (a b)).mp h)

theorem no_satisfaction (full : Bool) : ¬ Proof full [] (consequence truthSets) :=
  fun d => satisfaction_false ((consequence_iff _).mp (sound d))

theorem no_sufficient {full : Bool} {p : Form []} (d : Proof full [] (.imp p truthSets)) :
    ¬ Proof full [] (consequence p) :=
  fun g => satisfaction_false (sound d ((consequence_iff _).mp (sound g)))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
