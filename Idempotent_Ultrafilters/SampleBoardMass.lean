module

public import Idempotent_Ultrafilters.SampleBoardCode
public import Idempotent_Ultrafilters.SampleBoardPass
public import Idempotent_Ultrafilters.SampleDiagramMass
public import Idempotent_Ultrafilters.SampleGeneric

/-!
# Compact signed profile cores from almost sure board readings

The weight assumptions are invariant under null changes to the events.
Measurable representatives of the countably many positions preserve the
realized diagram and all its finite budget tests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName MeasureTheory Law Rel.Profile

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}

def realization (D : Board N) (E : I → Set Law.Sample) (s : Law.Sample) : Set ℕ :=
  {j | s ∈ E (D.p j)}

theorem compact {D : Board N} (h : TransitiveZF B) (hc : InternalChoice B)
    (hm : B.Countable) (hw : TransitiveZF W) (cw : InternalChoice W) (sub : B ⊆ W)
    (ix : D.Indexed W) {μ : Measure Law.Sample} [IsProbabilityMeasure μ]
    {E : I → Set Law.Sample} {σ : ℕ → Words.Word} {F : Tests}
    (weights : S.FullWeights μ E)
    (hb : Diagonal.BinaryTest W (SampleBudget.Affordable μ (D.diagram.events (D.realization E))))
    (read : ∀ᵐ s ∂μ, let H := {p | s ∈ E p}
      σ ⁻¹' support s.1 = N.row H D.maskLabel ∧
        ∀ j m, Bases.cell j m ∈ agreement F s ↔ D.agrees H j m) :
    ∃ L : Bool → V, (∀ b, L b ∈ W) ∧
      (∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W, Branch (L b) A R →
        ∃ v ∈ reals W, D.diagram.Pass b A R v) ∧
      ∀ n, 3 / 4 ≤ μ.real (treeEvent L σ F n) := by
  classical
  let u := D.realization (fun p => toMeasurable μ (E p))
  have eu : ∀ᵐ s ∂μ, u s = D.realization E s := by
    have all : ∀ᵐ s ∂μ, ∀ j : ℕ, s ∈ toMeasurable μ (E (D.p j)) ↔ s ∈ E (D.p j) := by
      apply ae_all_iff.mpr
      intro j
      exact (weights.measurable (D.p j)).toMeasurable_ae_eq
    filter_upwards [all] with s hs using Set.ext hs
  have measurable (i j) : MeasurableSet (D.diagram.events u i j) := by
    by_cases req : D.diagram.request i j
    · simpa only [Diagram.events,u,realization,Set.mem_ofPred_eq,req,and_true,
        Set.ofPred_mem_eq] using measurableSet_toMeasurable μ (E (D.p j))
    · simp [Diagram.events,req]
  have budget : Diagonal.BinaryTest W (SampleBudget.Affordable μ (D.diagram.events u)) := by
    intro l a b ha hb'
    apply (hb ha hb').congr
    intro v _
    have eq : (⋃ j < b v, D.diagram.events u (a v) j)ᶜ =ᵐ[μ]
        (⋃ j < b v, D.diagram.events (D.realization E) (a v) j)ᶜ := by
      filter_upwards [eu] with s e
      simp only [Set.mem_compl_iff,Set.mem_iUnion,Diagram.events,Set.mem_ofPred_eq,e]
    unfold SampleBudget.Affordable
    rw [measure_congr eq]
  apply Diagram.compact hw cw (ix.coded h hw sub) measurable budget
  filter_upwards [weights.generic h hc hm,read,eu] with s hg er es
  rw [es]
  let H := {p | s ∈ E p}
  let b := if ∃ q ∈ H, S.code q ∈ D.positive then true else false
  refine ⟨b,(pass_iff (D := D) h hg).mpr ⟨?_,er⟩⟩
  simp [b,H]

end Idempotent_Ultrafilters.Universe.Sample.Board
