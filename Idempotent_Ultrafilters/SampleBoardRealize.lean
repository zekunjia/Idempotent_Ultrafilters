module

public import Idempotent_Ultrafilters.SampleBoardPass

/-! # Realizers of a recovered generic presentation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}

open Law
open scoped Classical

/-- A listing of the labels gives a simultaneous reading of the yes
answers and all the rows, even without a board or a genericity hypothesis. -/
theorem SampleNames.reading (N : SampleNames S) (H : Set I) (ℓ : ℕ → V)
    (mem : ∀ i, ℓ i ∈ N.labels) (full : ∀ z ∈ N.labels, ∃ i, ℓ i = z) :
    ∃ F : Tests, ∃ s : Law.Sample, N.Reads H F s ∧
      ∀ j m, (SampleNames.Hit S H N.yes (ℓ j) ↔ m ∈ N.row H (ℓ j)) ↔ F j s m = s.2 j := by
  let F : Tests := fun j _ m => Decidable.decide (m ∈ N.row H (ℓ j))
  let s : Law.Sample := (fun _ => false,fun j => Decidable.decide (SampleNames.Hit S H N.yes (ℓ j)))
  refine ⟨F,s,⟨ℓ,mem,full,fun _ => decide_eq_true_iff,fun _ _ => decide_eq_true_iff⟩,?_⟩
  intro j m
  simp only [F,s,decide_eq_decide]
  exact iff_comm

namespace Sample.Board

variable {D : Board N} {H : Set I} {b : Bool} {A R U : Set ℕ}

/-- For an internal branch we need only the table of actual yes
answers, not a copy of the ambient random sample. -/
theorem recover (h : TransitiveZF B) (e : D.diagram.Pass b A R U) :
    let H := D.p '' U
    S.GroundGeneric H ∧ ((∃ q ∈ H, S.code q ∈ D.positive) ↔ b = true) ∧
    A = N.row H D.maskLabel ∧
    ∃ F : Tests, ∃ s : Law.Sample, N.Reads H F s ∧
      ∀ j m, Bases.cell j m ∈ R ↔ F j s m = s.2 j := by
  intro H
  have hg := generic h e
  have eq : U = D.p ⁻¹' H := by
    ext j
    constructor
    · exact fun hj => ⟨j,hj,rfl⟩
    · rintro ⟨i,hi,ev⟩
      exact (e.2.1 i j hi).1 (le_of_eq ev)
  obtain ⟨hit,mask,rows⟩ := (pass_iff h hg).mp (eq ▸ e : D.diagram.Pass b A R (D.p ⁻¹' H))
  obtain ⟨F,s,read,agree⟩ := N.reading H D.label D.entry D.full
  exact ⟨hg,hit,mask,F,s,read,fun j m => (rows j m).trans (agree j m)⟩

end Sample.Board

end Idempotent_Ultrafilters.Universe
