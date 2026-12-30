module

public import Idempotent_Ultrafilters.MassLedgerAtlas
public import Idempotent_Ultrafilters.MassLedgerClopen
public import Idempotent_Ultrafilters.MassAtlasRows
public import Idempotent_Ultrafilters.MassLedgerGeneric

/-! # Complete tables of names over the projected law -/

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

theorem exists_chart (h : TransitiveZF N) (hc : InternalChoice N) (hm : N.Countable)
    {μ : ProbabilityMeasure (Signals N (carrier h))}
    (g : Ground N (carrier h) μ) (co : (indexing h).Coherent μ) :
    Nonempty (Chart h hc μ) := by
  obtain ⟨w,hw,z,law⟩ := (g.flattened h (mem h)).present h hc hm (mem h)
  obtain ⟨u⟩ := nonempty h
  exact ⟨⟨w,hw,z,law,co,fun _ ev => z.express u law (Realization.nor u) ev⟩⟩

theorem charts (hm : N.Countable) :
    ∃ t : SampleNames c.model.stage.site, t.labels = carrier h₀ ∧ t.Complete ∧
      ∃ z ∈ t.labels, ∀ H : Set c.model.stage.P,
        (∀ i, i ∈ t.row H z ↔ c.model.stage.Hit H (c.model.atom (nat i))) ∧
        ∀ a : Member (carrier h₀),
          (SampleNames.Hit c.model.stage.site H t.yes a.val ↔ c.model.stage.Hit H (c.yes a.val)) ∧
          ∀ i, i ∈ t.row H a.val ↔ c.model.stage.Hit H (c.row a.val i) := by
  let L := c.atlas hm
  obtain ⟨t,tl,eq⟩ := L.code
  let f (i : ℕ) := c.model.atom (nat i)
  have mf : omegaGraph f ∈ N := by
    have t : Term N fun _ : Env 0 => omegaGraph f :=
      Term.graph_by h₀ (F := fun _ => f) (c.model.atom_term ((first N 0).num h₀))
    exact t.closed Fin.elim0 (fun i => Fin.elim0 i)
  have ev (i : ℕ) : c.model.stage.Event (f i) := c.model.bit_event (nat_coords N _ i)
  obtain ⟨a,u⟩ := c.onto hm f mf ev
  refine ⟨t,tl,?_,a.val,tl.symm ▸ a.property,fun H => ⟨fun i => ?_,fun b => eq H _ b.property⟩⟩
  · intro T mt _
    obtain ⟨b,mb,e⟩ := L.covers hc₀ mt
    exact ⟨b,tl.symm ▸ mb,fun H hg i => ((eq H b mb).2 i).trans (e H hg i)⟩
  apply ((eq H _ a.property).2 i).trans
  have p := c.z.meaning (ev i)
  exact ⟨fun hit => hit.mono (u i).event (ev i)
      ((u i).refines p (Eventually.of_forall fun _ => id)),
    fun hit => hit.mono (ev i) (u i).event (p.refines (u i) (Eventually.of_forall fun _ => id))⟩

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
