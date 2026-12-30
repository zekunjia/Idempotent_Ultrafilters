module

public import Idempotent_Ultrafilters.MassLedgerSupplyReturnBase
public import Idempotent_Ultrafilters.MassBoardAction

/-! # Translation invariance in the term coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

open LiteralCharge SupplyReturn
open scoped symmDiff

variable (d : System N W v R)

theorem supplied_stationary : Stationary d.model (supplied d) := by
  intro g
  rw [supplied_eq,Law.Cube.map_map _ (translate_measurable _ _) (feed_measurable d)]
  refine Eq.trans ?_ (congrArg (fun μ => μ.map (feed d)) (d.stationary g))
  rw [Law.Cube.map_map _ (feed_measurable d) (show Measurable (move (B := d.B) d.model g) from
    Measurable.of_eval fun _ => measurable_pi_apply _)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [seed d g] with b hb
  funext i
  rcases i with n|⟨k,t⟩
  · have zero : (⟨∅ ∆ g.val,mask_xor d.model (empty_mask d.model) g.property⟩ :
        Member (masks N)) = g := Subtype.ext ((symm_comm _ _).trans (symm_empty _))
    change Syntax.shifted g (feed d b) n =
      side (⟨∅ ∆ g.val,_⟩ : Member (masks N)) b (.inl n)
    rw [zero,hb]
  · rfl

theorem supplied_coherent (hm : N.Countable) : (indexing d.model).Coherent (supplied d) :=
  (indexing d.model).duplicate_coherent d.model hm (mem d.model) (law d)

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
