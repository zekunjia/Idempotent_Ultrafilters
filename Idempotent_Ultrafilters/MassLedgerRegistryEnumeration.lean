module

public import Idempotent_Ultrafilters.MassLedgerRegistryIndex
public import Idempotent_Ultrafilters.LawLiteralIndex
public import Idempotent_Ultrafilters.LawReindexPrograms

/-! # Enumeration of all live registry addresses in the collapse extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

open Collapse

theorem nonempty (h : TransitiveZF N) : Nonempty (Member (carrier h)) := by
  obtain ⟨p⟩ := Program.nonempty h
  let L : Layout N := ⟨p,p,p⟩
  exact ⟨⟨address L 0,(live h L 0).mpr L.shape.root⟩⟩

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem enumeration (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N) (hc' : InternalChoice N) :
    ∃ s : ℕ → Member (carrier m.zf),
      omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G ∧ Function.Surjective s := by
  let W := (site h e.height).ext G
  have w : TransitiveZF W := (site h e.height).generic_extension h hg
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m hc'
  obtain ⟨a⟩ := Position.library w p mp onto
  let s (i : ℕ) : Member (carrier m.zf) :=
    ⟨address (a.row i.unpair.1) (Position.Library.active (a.row i.unpair.1) i.unpair.2),
      (live m.zf _ _).mpr (Position.Library.live_active _ _)⟩
  refine ⟨s,?_,?_⟩
  · apply omegaGraph_of_term w
    have r := Layout.split_term w ((first W 0).num w)
    exact ((a.shape_at w r.1).pair ((Layout.Graft.array w a.tests r.1).pair
      (Layout.Graft.array w a.directories r.1) w) w).pair (a.active_at w r.1 r.2) w
  intro x
  obtain ⟨L,i,hi,hx⟩ := (index m.zf _).mp x.property
  obtain ⟨r,rfl⟩ := a.onto L
  refine ⟨Nat.pair r i,Subtype.ext ?_⟩
  simp [s,Position.Library.active,hi,hx]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
