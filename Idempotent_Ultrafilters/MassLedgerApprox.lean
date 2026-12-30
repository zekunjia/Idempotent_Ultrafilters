module

public import Idempotent_Ultrafilters.MassLedgerTruth

/-! # Internal finite truth tables and their quantitative bounds -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Local

open System.GroundMass Indexing
open scoped symmDiff

variable (d) (q : Syntax N d.B)

open Law.Cube

variable (z : Realization d) (t : Member d.B) (n k : ℕ)

theorem estimate :
    let u := result d q t.val n k
    u ∈ System.GroundMass.tables N ∧ FiniteV (leftPart u) ∧
      z.law.toMeasure.real ((digits d q t ∘ z.raw) ⁻¹'
        (table u ∆ request d q t n)) < (1/2 : ℝ) ^ k := by
  let X := digits d q t ∘ z.raw
  let D := inputs d q t.val
  let s := d.equation q (ZFSet.pair ∅ t.val) n
  let U := request d q t n
  have mD : D ∈ N := (inputs_term d q (Term.param
    (d.model.transitive d.mb t.property))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have a : z.Meaning s (X ⁻¹' U) := by
    apply (z.agreement q (origin d.model) t n).congr
    exact Eventually.of_forall fun y => (request_iff d q t n (z.raw y)).symm
  have hu : MeasurableSet U := request_measurable d q t n
  have m : Measurable X := Measurable.of_eval fun i =>
    measurable_to_bool (Law.Cube.measurable
      ((isClopen_discrete {true}).preimage ((continuous_apply i).comp
        ((continuous d q t).comp z.raw_continuous))))
  have ag : Agree z.law X z.law X := Agree.of_map_eq m m rfl
  obtain ⟨c,hc⟩ := Event.exists_code hu
  obtain ⟨J,S,err,_⟩ := ag.approximate c (ENNReal.ofReal_pos.mpr (tolerance_pos k))
  obtain ⟨u,mu,fu,eq⟩ := from_table d.model J S
  have r := (ENNReal.toReal_lt_toReal (ne_of_lt (err.trans_le le_top)) ENNReal.ofReal_ne_top).mpr err
  rw [ENNReal.toReal_ofReal (tolerance_pos k).le,← c.preimage,hc,← Event.preimage,
    ← eq] at r
  have e : u ∈ admissible d D s k := ZFSet.mem_sep.mpr ⟨mu,fu,by rw [cost d q z t fu a]; exact r⟩
  obtain ⟨mt,ft,et⟩ := ZFSet.mem_sep.mp (chosen d mD a.event.1 ⟨u,e⟩)
  refine ⟨mt,ft,?_⟩
  rw [cost d q z t ft a] at et
  rw [preimage_symmDiff]
  exact et.trans (tolerance_lt k)

end Local

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
