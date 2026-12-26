module

public import Idempotent_Ultrafilters.BoundedSearch
public import Idempotent_Ultrafilters.ObserveTable
public import Idempotent_Ultrafilters.SelectiveTransfer

/-! # Reservoir bounds for simultaneous coupling searches -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Search

open Set Filter MeasureTheory Words Selective
open scoped Classical

theorem bounded_transfer {p : Ultrafilter ℕ} (hp : IsSelective p)
    {c : Word ↪ ℕ} {C : Set Triple}
    (h : ∀ b : Query, support b.2 ∈ p → ¬ ∃ r, Certificate c C b r)
    (g : ℕ → Ordinal.{0}) :
    ∃ H ∈ p, ∀ b : Query, support b.2 ⊆ H → (support b.2).Infinite →
      ∀ e : Node → ℕ, ¬ Certificate c C b (g ∘ e) := by
  obtain ⟨D,hD,he⟩ := reports_as_tree c C g
  have hg (x : Bits) (z : ℕ → ℕ) (hz : (x,z) ∈ D) : supp x ∉ p := by
    obtain ⟨⟨a,e⟩,hr⟩ := (he x).mp ⟨z,hz⟩
    exact fun hx => h (a,x) hx ⟨g ∘ e,hr⟩
  obtain ⟨H,hH,hx⟩ := hp.transfer hD hg
  refine ⟨H,hH,fun b hb hi e hr => ?_⟩
  obtain ⟨z,hz⟩ := (he b.2).mpr ⟨(b.1,e),hr⟩
  exact hi (hx _ _ hz hb)

theorem reservoir_law {p : Ultrafilter ℕ} (hp : IsSelective p)
    (K : Catalog) (c : Word ↪ ℕ) :
    ∃ (ν : ProbabilityMeasure Sample) (C : Set Triple), ν.map Prod.fst = fair ∧
      IsClosed C ∧ (∀ A X, X ∈ p → Coupled ν.val (Paired K.tests A X)) ∧
      (∀ b : Query, (¬ Solvable K.tests ν.val b) ↔
        ∃ (g : ℕ → Ordinal.{0}) (e : Node → ℕ), Certificate c C b (g ∘ e)) ∧
      (∀ g : ℕ → Ordinal.{0}, ∃ H ∈ p, ∀ b : Query, support b.2 ⊆ H →
        (support b.2).Infinite → ∀ e : Node → ℕ, ¬ Certificate c C b (g ∘ e)) := by
  have large (X : Set ℕ) (hx : X ∈ p) : X.Infinite := by
    intro hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    obtain ⟨k,hk,hg⟩ := Ultrafilter.nonempty_of_mem (inter_mem hx (hp.1.tail (m+1)))
    exact Nat.not_succ_le_self m (hg.trans (hm hk))
  obtain ⟨ν,hf,hp'⟩ := K.paired_law (v := p) large
  have : IsProbabilityMeasure ν.val := ν.property
  obtain ⟨C,hC,h⟩ := failure_tree K.measurable_tests ν.val c
  refine ⟨ν,C,hf,hC,hp',fun b => (h b).trans (ranked_iff_enumerated c C b),
    bounded_transfer hp ?_⟩
  exact fun b hb hr => (h b).mpr hr (hp' _ _ hb)

end Idempotent_Ultrafilters.Law.Search
