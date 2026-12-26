module

public import Idempotent_Ultrafilters.ArithmeticDegreeInternal
public import Idempotent_Ultrafilters.ArithmeticDegreeFixed
public import Idempotent_Ultrafilters.ArithmeticFilterFc

/-! # A common finite presentation for the comparison and open codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Lambda.Henkin.Tables Programs PRCode.Vocabulary

variable {H : List (Form [])}

theorem fixed_tests (g : Grounded Γ) {p : Form (N::R::Γ)} (a : Elementary p) :
    BasicProof [fcBase,projection] (universal (statement p)) := by
  apply Henkin.complete
  intro C e prem
  have he : @e = @Chain.emptyAssignment .elementary C := by funext t v; cases v
  subst e
  have b := (holds_fcBase C).mp (prem fcBase (by simp))
  apply holds_universal _ g
  exact fun w => fixed (projects (prem _ (by simp)) (basicLaws b)) w a

structure Suite (H : List (Form [])) : Prop where
  fixed_codes : ∀ {Γ}, Grounded Γ → ∀ {p : Form (N::R::Γ)}, Elementary p →
    BasicProof (projection :: H) (universal (statement p))
  trees : BasicProof (truthSets :: H) (.all R (statement trees))
  queries : BasicProof (truthSets :: H) (.all R (statement queries))

theorem of_tests (base : BasicProof H fcBase) (syn : BasicProof H fcSyntax)
    (tr : BasicProof H fcTree) (dom : BasicProof H fcDomain) : Suite H := by
  have discharge {p q : Form []} (d : BasicProof H q)
      (w : BasicProof [fcBase,fcSyntax,q,truthSets] p) : BasicProof (truthSets :: H) p := by
    have a : BasicProof [truthSets] (.imp q (.imp fcSyntax (.imp fcBase p))) :=
      .intro (.intro (.intro w))
    exact .mp (.mp (.mp (a.mono (by simp)) d.add) syn.add) base.add
  refine ⟨?_,discharge tr tree_tests,discharge dom query_tests⟩
  intro Γ g p a
  have t : BasicProof [projection] (.imp fcBase (universal (statement p))) :=
    .intro (fixed_tests g a)
  exact .mp (t.mono (by simp)) base.add

theorem joint :
    ∃ heads extra, let H := presentation machines heads extra
      Calibration.Comparison H ∧ BasicProof H filterSentence ∧ Suite H := by
  obtain ⟨a,b,m,t⟩ := Calibration.comparison_with_filter_laws
  have h : ∀ p ∈ [fcBase,fcSyntax,fcTree,fcDomain], Programs.Proves machines p := by
    simp only [List.forall_mem_cons]
    exact ⟨Programs.prove (fun _ d => d.base Calibration.trees.toWordOps),
      Programs.prove (fun _ d => d.syntaxTests Calibration.trees.toSyntaxOps),
      Programs.prove (fun _ d => d.tree Calibration.trees),
      Programs.prove (fun _ d => d.domain Calibration.queries.toDomainOps),List.forall_mem_nil _⟩
  obtain ⟨c,d,q⟩ := common_presentation _ h
  simp only [List.forall_mem_cons] at q
  obtain ⟨x,y,z,w,_⟩ := q
  let K := presentation machines (a ++ c) (b ++ d)
  have i : presentation machines a b ⊆ K :=
    presentation_mono (List.subset_append_left _ _) (List.subset_append_left _ _)
  have j : presentation machines c d ⊆ K :=
    presentation_mono (List.subset_append_right _ _) (List.subset_append_right _ _)
  exact ⟨_,_,m.extend i (presentation_scheme _ _ _),t.mono i,
    of_tests (x.mono j) (y.mono j) (z.mono j) (w.mono j)⟩

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
