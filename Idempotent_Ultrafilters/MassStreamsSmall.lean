module

public import Idempotent_Ultrafilters.CollapseMassCover
public import Idempotent_Ultrafilters.CollapseMassClosure
public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.UniverseTrackLift

/-! # Counting the sequences of an intermediate model in the full collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N W : Set V} {A C s : V}

/-- Graphs of all full sequences in the given universe with alphabet C. -/
def sequences (M : Set V) (C : V) :=
  ZFSet.sep (fun z => z = omegaGraph (readAt z) ∧ ∀ i, readAt z i ∈ C)
    (internalPower M (ZFSet.prod ZFSet.omega C))

theorem mem_sequences :
    s ∈ sequences M C ↔ s ∈ M ∧ s = omegaGraph (readAt s) ∧ ∀ i, readAt s i ∈ C := by
  rw [sequences,ZFSet.mem_sep,mem_internalPower]
  refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
  intro z hz
  rw [e.2.1] at hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  exact ZFSet.mem_prod.mpr ⟨_,nat_mem_omega i,_,e.2.2 i,rfl⟩

private theorem index_mem (h : TransitiveZF M) (mc : C ∈ M) :
    ZFSet.prod ZFSet.omega C ∈ M :=
  ((Term.param h.infinity).product (Term.param mc) h).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem sequences_mem (h : TransitiveZF M) (mc : C ∈ M) : sequences M C ∈ M := by
  have d : Definable M fun v : Env 1 =>
      v 0 = omegaGraph (readAt (v 0)) ∧ ∀ i, readAt (v 0) i ∈ C := by
    have z := first M 0
    apply (z.eq (z.trackGraph h (F := id) (fun t => t))).and
    apply allNat h
    exact (z.weaken.readAt ((first M 1).num h) h).mem (Term.param mc)
  obtain ⟨S,ms,es⟩ := d.separate h (internalPower_mem h (index_mem h mc))
  have eq : sequences M C = S := ZFSet.ext fun _ => ZFSet.mem_sep.trans (es _).symm
  rwa [eq]

/-- No membership assumption on the subfamily A is necessary. -/
theorem SmallSet.streams (power : SmallSet W (internalPower M (ZFSet.prod ZFSet.omega C)))
    (ok : ∀ s ∈ A, s ∈ M ∧ s = omegaGraph (readAt s) ∧ ∀ i, readAt s i ∈ C) :
    SmallSet W A :=
  power.subset fun s hs => (ZFSet.mem_sep.mp
    (show s ∈ sequences M C from mem_sequences.mpr (ok s hs))).1

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

theorem small_streams (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N) (cn : InternalChoice N)
    (mc : C ∈ N) (sm : SmallSet ((site h e.height).ext G) C)
    (ok : ∀ s ∈ A, s ∈ N ∧ s = omegaGraph (readAt s) ∧ ∀ i, readAt s i ∈ C) :
    SmallSet ((site h e.height).ext G) A := by
  have hw := (site h e.height).generic_extension h hg
  have mp := index_mem m.zf mc
  have sp := SmallSet.cross hw (SmallSet.omega hw) sm (m.sub hg mp) fun _ hz => by
    obtain ⟨x,hx,y,hy,ez⟩ := ZFSet.mem_prod.mp hz
    exact ⟨x,hx,y,hy,ez.symm⟩
  exact (small_power_of_cover e h hc hg m mp (mass_cover e h hc hg m cn mp sp)).streams ok

end Collapse

end Idempotent_Ultrafilters.Universe
