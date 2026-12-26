module

public import Idempotent_Ultrafilters.FcTrackedLogic
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.LambdaIteration

/-! # Arithmetic comprehension and induction from compositional truth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open SmallSearch
open Lambda.Henkin (Frame)

variable {C : Chain .elementary} (d : C.Framed false) [laws : d.model.SyntaxLaws]
include d laws

theorem Framed.represents (t : C.Holds C.emptyAssignment truthSets)
    (e : Assignment C.tower Γ) {p : Form (N::Γ)} (hp : Elementary p) :
    C.Holds e (SmallSearch.represents p) := by
  have u : d.model.Projects := ⟨d.model.project_of_sat (d.holds_truthSets.mp t)⟩
  have init : Runs d [] (fun _ => e) := fun v => Tracks.const (embed C (e v))
  choose r hr using embed_surjective C N
  let P : d.model.Num → Prop := fun i => C.Holds (Assignment.cons (r i) e) p
  have test : Frame.Numeric d.model [Lambda.N] (fun v => P v.2) :=
    Runs.formula (Runs.more init hr) u hp
  obtain ⟨f,a⟩ := test.abstract (P := P)
  rw [SmallSearch.represents,holds_ex]
  obtain ⟨x,hx⟩ := embed_surjective C R f
  refine ⟨x,?_⟩
  rw [shows,holds_all]
  intro i
  rw [holds_iff,holds_next,isZero,holds_eq]
  change apply C 0 N (embed C x) (embed C i) = C.zero ↔ _
  erw [hx]
  exact (a (embed C i)).trans (replug e hp (hr _))

theorem Framed.arithmetic (t : C.Holds C.emptyAssignment truthSets)
    (e : Assignment C.tower Γ) {p : Form (N::Γ)} (hp : Elementary p) :
    C.Holds e (comprehension p) ∧ C.Holds e (inductionScheme p) := by
  have a := d.represents t e hp
  have m : ∀ q ∈ [SmallSearch.represents p], C.Holds e q := by simpa using a
  exact ⟨proof (bounded first) m,proof (induction_of_code first) m⟩

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
