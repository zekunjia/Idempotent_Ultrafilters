module

public import Idempotent_Ultrafilters.MassSeedRestrict

/-! # Preservation of samples and equations under restriction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {w z : V → ℝ}

set_option synthInstance.maxSize 512

namespace Restrict

variable {μ : ProbabilityMeasure (Sheet B)} {ν : ProbabilityMeasure (Sheet D)}
  {C L : Listing} {s : ℕ → Member B}

theorem interpreted (j : B ⊆ D) (e : ν.map (sheet j) = μ)
    (a : Interprets μ numbers.toEmbedding s C.tests) :
    Interprets ν numbers.toEmbedding (up j ∘ s) C.tests := by
  subst μ
  exact ae_of_ae_map (sheet_measurable j).aemeasurable a

theorem sample_law (j : B ⊆ D) (e : ν.map (sheet j) = μ) :
    ν.map (sample numbers.toEmbedding (up j ∘ s)) = μ.map (sample numbers.toEmbedding s) := by
  rw [← e,Law.Cube.map_map _ (sample_measurable _ _) (sheet_measurable j)]
  rfl

theorem compatible (d : System N W v R) (hm : N.Countable) (hv : univ ∈ v)
    {f g : ℕ → Member d.B}
    (a : Interprets d.law numbers.toEmbedding f C.tests)
    (b : Interprets d.law numbers.toEmbedding g L.tests)
    {u : ℕ → ℕ} (e : ∀ i, C.term i = L.term (u i)) :
    d.law.map (sample numbers.toEmbedding f) =
      (d.law.map (sample numbers.toEmbedding g)).map (Reindex.pull u) := by
  rw [Law.Cube.map_map _ (Reindex.continuous u).measurable (sample_measurable _ _)]
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [d.agreement hm hv,a,b] with y hy ha hb
  obtain ⟨Y,_,t⟩ := hy
  have p := Reindex.given_agreement t ha
  have q := Reindex.given_agreement t hb
  exact Prod.ext rfl (funext fun i => (Reindex.term_eq p q rfl (e i)).1)

theorem same (d : System N W v R) (hm : N.Countable) (hv : univ ∈ v)
    {f g : ℕ → Member d.B}
    (a : Interprets d.law numbers.toEmbedding f C.tests)
    (b : Interprets d.law numbers.toEmbedding g C.tests) :
    d.law.map (sample numbers.toEmbedding f) = d.law.map (sample numbers.toEmbedding g) := by
  rw [compatible d hm hv a b (u := id) (fun _ => rfl)]
  exact Subtype.ext (Measure.map_id (μ := _))

end Restrict

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
