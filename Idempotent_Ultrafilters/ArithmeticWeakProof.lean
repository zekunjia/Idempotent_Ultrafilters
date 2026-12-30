module

public import Idempotent_Ultrafilters.ArithmeticWeakUnion
public import Idempotent_Ultrafilters.FcBridgeProof
public import Idempotent_Ultrafilters.LambdaStrictNormalize
public import Idempotent_Ultrafilters.LambdaLowTransfer

/-! # Closed derivations of the three elementary Baire lemmas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak

open Chain Programs PRCode.Vocabulary
open Lambda.Henkin.Tables

def lemmas : Form [] := meeting.and (noCode.and step)

theorem tests : BasicProof [fcBase,projection] lemmas := by
  apply Henkin.complete
  intro C e prem
  have he : @e = @Chain.emptyAssignment .elementary C := by funext t v; cases v
  subst e
  have b := (holds_fcBase C).mp (prem fcBase (by simp))
  let v := basicLaws b
  have h := projects (prem projection (by simp)) v
  exact holds_and.mpr ⟨holds_meeting v h,holds_and.mpr ⟨holds_noCode v h,holds_step v h⟩⟩

theorem of_base {H : List (Form [])} (base : BasicProof H fcBase) :
    BasicProof (projection :: H) lemmas := by
  have t : BasicProof [projection] (.imp fcBase lemmas) := .intro tests
  exact .mp (t.mono (by simp)) base.add

theorem elementary : Programs.Proves machines (.imp projection lemmas) := by
  have h : Programs.Proves machines fcBase :=
    Programs.prove (fun _ d => d.base Calibration.trees.toWordOps)
  obtain ⟨H,m,b⟩ := h
  exact ⟨H,m,.intro (of_base b)⟩

private def check : {Γ : Lambda.Ctx} → Lambda.Form Γ → Bool
  | _, .eq _ _ | _, .bot => true
  | _, .imp p q | _, .and p q => check p && check q
  | _, .all t p | _, .ex t p => Decidable.decide (Lambda.Small t) && check p

private theorem local_of_check {Γ : Lambda.Ctx} {p : Lambda.Form Γ} (h : check p = true) :
    Lambda.Low.LocalForm p := by
  induction p with
  | eq | bot => trivial
  | imp _ _ i j | and _ _ i j =>
    simp only [check,Bool.and_eq_true] at h
    exact ⟨i h.1,j h.2⟩
  | all _ _ i | ex _ _ i =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,i h.2⟩

theorem visible : Lambda.Low.LocalForm (IntoLambda.formula (.imp projection lemmas)) :=
  local_of_check rfl

theorem visible_truth : Lambda.Low.LocalForm (IntoLambda.formula truthSets) :=
  local_of_check rfl

theorem visible_projection : Lambda.Low.LocalForm (IntoLambda.formula projection) :=
  local_of_check rfl

/-- Only the projection instance of arithmetic comprehension is used;
neither an indexed recursion axiom nor a satisfaction hypothesis occurs. -/
theorem subsystems :
    Lambda.Strict.Derive [] (Lambda.Strict.translate
      (IntoLambda.formula (.imp projection lemmas))) ∧
    Lambda.SK.Derive [] (Lambda.SK.translate (IntoLambda.formula (.imp projection lemmas))) :=
  ⟨Lambda.Strict.normalize
    (Lambda.Low.conserve (by simp) (by simp) visible (IntoLambda.eliminate elementary)),
    IntoLambda.subsystem elementary⟩

/-- The three auxiliary derivations share a presentation with the filter
laws, all comparisons, tuple codes (via `Suite.tuple_codes` and
`Suite.no_index`) and the iteration scheme. -/
theorem common :
    ∃ heads extra, let H := presentation machines heads extra
      Calibration.Comparison H ∧ BasicProof H filterSentence ∧ Suite H ∧
      BasicProof (projection :: H) lemmas ∧
      ∀ {Γ}, Grounded Γ → ∀ {p : Form (N::R::R::Γ)}, Elementary p →
        BasicProof (truthSets :: H) (universal (Row.statement p)) := by
  obtain ⟨a,b,m,f,s,_,_,r⟩ := with_iteration
  have h : Programs.Proves machines fcBase :=
    Programs.prove (fun _ d => d.base Calibration.trees.toWordOps)
  obtain ⟨c,d,k⟩ := common_presentation [fcBase] (fun _ e => List.mem_singleton.mp e ▸ h)
  let K := presentation machines (a ++ c) (b ++ d)
  have i : presentation machines a b ⊆ K :=
    presentation_mono (List.subset_append_left _ _) (List.subset_append_left _ _)
  have j : presentation machines c d ⊆ K :=
    presentation_mono (List.subset_append_right _ _) (List.subset_append_right _ _)
  refine ⟨_,_,m.extend i (presentation_scheme _ _ _),f.mono i,s.mono i,
    of_base ((k fcBase (by simp)).mono j),?_⟩
  intro Γ g p w
  exact (r g w).mono fun _ z => List.mem_cons.mpr ((List.mem_cons.mp z).imp id (@i _))

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak
