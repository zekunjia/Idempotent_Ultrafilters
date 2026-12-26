module

public import Idempotent_Ultrafilters.UniverseGeneric
public import Idempotent_Ultrafilters.UniverseEnlarge

/-! # From generic hits to uniform density on a cone -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName

variable {M : Set V}

theorem generic_dense (h : TransitiveZF M) {G : Set (Reservoir M)} (hg : Generic G)
    {P : Set ℕ → Set ℕ → Prop}
    (d : ∀ {k : ℕ} {a y : Env k → Set ℕ}, RealTerm M a → RealTerm M y →
      Definable M fun v => P (a v) (y v))
    (hit : ∀ A ∈ reals M, ∀ X ∈ genericFamily G,
      ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧ P A Y) :
    ∃ D ∈ reals M, D.Infinite ∧ ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
      ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧ P A Y := by
  let Bad (X : Set ℕ) := ∃ A ∈ reals M, ¬ ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧ P A Y
  have test : Definable M (fun v : Env 1 => Bad (asReal (v 0))) := by
    unfold Bad
    apply exReal h
    apply Definable.neg
    apply exReal h
    have x := ((first M 0).toReal h).weaken.weaken
    have a := ((first M 1).toReal h).weaken
    have y := (first M 2).toReal h
    exact (subsetReal h y x).and ((infinite_def h y).and (d a y))
  by_contra ne
  have dense (p : Reservoir M) : ∃ q ≤ p, Bad q.val := by
    by_contra no
    apply ne
    refine ⟨p.val,p.mem,p.inf,fun A ha X hx sub inf => ?_⟩
    by_contra failed
    exact no ⟨⟨X,hx,inf⟩,Reservoir.of_subset sub,A,ha,failed⟩
  obtain ⟨q,hq,A,ha,failed⟩ := hg.hit h Bad test dense
  exact failed (hit A ha _ ⟨q,hq,rfl⟩)

end Idempotent_Ultrafilters.Universe.Rel.Profile
