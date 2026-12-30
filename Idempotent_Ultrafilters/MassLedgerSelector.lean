module

public import Idempotent_Ultrafilters.MassLedgerSelectorBase
public import Idempotent_Ultrafilters.MassLedgerAtlas

/-! # Coded selectors of generic conditions from the unshifted profile -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family}

set_option synthInstance.maxSize 512

namespace Registry.Chart

open Indexing

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))} (c : Chart h₀ hc₀ ν)

variable {s : ℕ → Member (carrier h₀)} {p : ℕ → c.model.stage.P}

/-- Find, in the outer model, the first index of a constant copy of
each condition. An enumeration may repeat labels and conditions. -/
theorem condition_selector (hW : TransitiveZF W) (sub : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (hm : N.Countable) (mp : omegaGraph (fun j => c.model.stage.site.code (p j)) ∈ W) :
    ∃ f, MapCode W f ∧ ∀ j, c.Reads (s (f j)).val (c.model.stage.site.code (p j)) := by
  obtain ⟨B,mB,e⟩ := c.relation
  let E (j i : ℕ) := ZFSet.pair (s i).val (c.model.stage.site.code (p j)) ∈ B
  have test : Diagonal.BinaryTest W E := fun hj hi =>
    (Term.param (sub mB)).relation (Diagonal.term hW ms hi) (Diagonal.term hW mp hj) hW
  have total (j) : ∃ i, E j i := by
    have ep := (c.z.observed (p j)).event
    obtain ⟨a,ma,eq⟩ := (c.atlas hm).complete (fun _ => c.model.stage.site.code (p j))
      (constant_mem h₀ ep.1) (fun _ => ep)
    obtain ⟨i,ei⟩ := onto ⟨a,ma⟩
    refine ⟨i,(e (s i) _ ep).mpr ?_⟩
    rw [ei]
    intro n
    have x := (c.row_meaning ⟨a,ma⟩ n).event
    exact ⟨(below_iff h₀ c.model.stage.alg c.charge x.2 ep.2).mp (eq n).1,
      (below_iff h₀ c.model.stage.alg c.charge ep.2 x.2).mp (eq n).2⟩
  have g : Unary W (Diagonal.pick total) := Diagonal.least hW test total
  exact ⟨_,g.graph_mem hW,fun j =>
    (e _ _ (c.z.observed (p j)).event).mp (Diagonal.pick_spec total j)⟩

/-- Reading the odd digit of the chosen answer suffices simultaneously
for the entire list of generic conditions. -/
theorem selector_hits (hW : TransitiveZF W) (sub : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (hm : N.Countable) (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    (mp : omegaGraph (fun j => c.model.stage.site.code (p j)) ∈ W) :
    ∃ g, MapCode W g ∧ ∀ᵐ y ∂c.z.law.toMeasure, ∀ i,
      g i ∈ Rel.Profile.Tag.raw (project h₀ s (c.z.raw y)) ↔ p i ∈ c.z.filter y := by
  obtain ⟨f,mf,eq⟩ := c.condition_selector hW sub ms onto hm mp
  have mg : Unary W fun i => f i + f i + 1 := by
    intro k i hi
    have a := apply_number hW (f := f) mf hi
    exact (plus hW a a).succ hW
  refine ⟨_,mg.graph_mem hW,ae_all_iff.mpr fun i => ?_⟩
  filter_upwards [c.answer_reads r hu (s (f i)) (p i) (eq i)] with y hy
  rw [Rel.Profile.Tag.odd_bit]
  exact hy

end Registry.Chart

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
