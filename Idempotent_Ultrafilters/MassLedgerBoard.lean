module

public import Idempotent_Ultrafilters.MassLedgerReturn
public import Idempotent_Ultrafilters.MassLedgerSelector
public import Idempotent_Ultrafilters.MassLedgerRegionLabels
public import Idempotent_Ultrafilters.LawBorelSystem

/-! # The conull region is coded over the outer model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

namespace Chart

variable (c : Chart h₀ hc₀ ν)

open Indexing

theorem board (hm : N.Countable) (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    (s : ℕ → Member (carrier h₀)) {t : SampleNames c.model.stage.site}
    (tb : t.labels = carrier h₀) (D : Sample.Board t)
    (chart : ∀ H : Set c.model.stage.P,
        (∀ i, i ∈ t.row H D.maskLabel ↔ c.model.stage.Hit H (c.model.atom (nat i))) ∧
        ∀ a : Member (carrier h₀),
          (SampleNames.Hit c.model.stage.site H t.yes a.val ↔ c.model.stage.Hit H (c.yes a.val)) ∧
          ∀ i, i ∈ t.row H a.val ↔ c.model.stage.Hit H (c.row a.val i)) :
    ∀ᵐ y ∂c.z.law.toMeasure,
      c.model.stage.site.GroundGeneric (c.z.filter y) ∧
      (∀ i, (project h₀ s (c.z.raw y)).1 (numbers.symm i) = true ↔
        i ∈ t.row (c.z.filter y) D.maskLabel) ∧
      (∀ i, (project h₀ s (c.z.raw y)).2 i = true ↔
        SampleNames.Hit c.model.stage.site (c.z.filter y) t.yes (s i).val) ∧
      ∀ n, D.ReturnAt univ (c.z.filter y) n := by
  let _ := countable_member h₀ hm (mem h₀)
  let u (i : ℕ) : Member (carrier h₀) := ⟨D.label i,tb ▸ D.entry i⟩
  have seed (i : ℕ) : c.z.Meaning (c.model.atom (nat i)) {y | c.z.raw y (.inl i) = true} :=
    c.z.meaning (c.model.bit_event (nat_coords N _ i))
  filter_upwards [c.z.generic hm,ae_all_iff.mpr (fun i => (seed i).hits hm),
    ae_all_iff.mpr (fun a => (c.answer_meaning a).hits hm),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => (c.row_meaning (u i) j).hits hm),
    ae_all_iff.mpr (c.return_match r hu u)] with y gen bit ans row ret
  obtain ⟨mask,read⟩ := chart (c.z.filter y)
  have hit (a : Member (carrier h₀)) := (ans a).trans (read a).1.symm
  refine ⟨gen,fun i => ?_,fun i => hit (s i),fun n => ?_⟩
  · simp only [project,Equiv.apply_symm_apply]
    exact (bit i).trans (mask i).symm
  obtain ⟨m,le,e⟩ := ret n
  refine ⟨m,mem_univ _,le,fun i hi => ?_⟩
  exact ((hit (u i)).symm.trans (Bool.eq_iff_iff.mp (e i hi).symm)).trans
    ((row i m).trans ((read (u i)).2 m).symm)

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
