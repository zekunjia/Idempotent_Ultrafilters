module

public import Idempotent_Ultrafilters.MassLedgerRegistryIndex
public import Idempotent_Ultrafilters.MassLedgerProjection
public import Idempotent_Ultrafilters.LawLiteralChargeLaw
public import Idempotent_Ultrafilters.LawLiteralIndex

/-! # Putting the joint law on the canonical term registry -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

open Position.Library

noncomputable def supplied (d : System N W v R) :=
  (LiteralCharge.law d).map ((indexing d.model).duplicate d.model)

variable (h : TransitiveZF N)

theorem has_position (x : Member (carrier h)) :
    ∃ p : Position N, ∀ (L : Layout N) (i : ℕ) (hi : L.live i), x.val = address L i →
      p = atLive h L 1 i hi := by
  obtain ⟨L,i,hi,e⟩ := (index h _).mp x.property
  refine ⟨atLive h L 1 i hi,?_⟩
  intro J j hj eq
  obtain ⟨rfl,rfl⟩ := inject (e.symm.trans eq)
  rfl

noncomputable def representative (t : Member (carrier h)) := (has_position h t).choose

theorem rep_at {L : Layout N} {i : ℕ} (hi : L.live i) :
    representative h ⟨address L i,(live h L i).mpr hi⟩ = atLive h L 1 i hi :=
  (has_position h ⟨address L i,(live h L i).mpr hi⟩).choose_spec L i hi rfl

theorem rep_eq (t : Member (carrier h)) :
    (representative h t).term = (indexing h).term t := by
  obtain ⟨L,i,hi,e⟩ := (index h _).mp t.property
  rw [value h e,representative,(has_position h t).choose_spec L i hi e]
  rfl

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
