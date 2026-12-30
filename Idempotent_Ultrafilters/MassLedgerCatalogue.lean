module

public import Idempotent_Ultrafilters.MassLedgerRegistryEnumeration
public import Idempotent_Ultrafilters.LawLiteralRead

/-! # An indexed listing with no special native slots -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

open Position.Library Layout

variable (a : Position.Library N W) (h : TransitiveZF N)

noncomputable def position (i : ℕ) :=
  atNode h (a.row i.unpair.1) 1 i.unpair.2.unpair.2

noncomputable def slots (i : ℕ) : Member (carrier h) :=
  ⟨address (a.row i.unpair.1) (Position.Library.active (a.row i.unpair.1) i.unpair.2.unpair.2),
    (live h _ _).mpr (live_active _ _)⟩

noncomputable def link (i n : ℕ) :=
  nextAt (a.row i.unpair.1) i.unpair.1 1 i.unpair.2.unpair.2 n

theorem linked (i n : ℕ) :
    (link a i n).map (position a h) = (position a h i).child n := by
  rw [position,← a.next_at h]
  unfold link nextAt
  simp only [one_ne_zero,ite_false]
  split
  · simp [position,point,addr]
  · rfl

theorem entry (i : ℕ) :
    (indexing h).term (slots a h i) = (position a h i).term := by
  rw [value h (x := slots a h i) (L := a.row i.unpair.1)
    (i := Position.Library.active (a.row i.unpair.1) i.unpair.2.unpair.2) rfl]
  simp only [position,atNode,atLive,one_ne_zero,ite_false]
  rfl

theorem slots_mem (w : TransitiveZF W) :
    omegaGraph (fun i => (slots a h i).val) ∈ W := by
  apply omegaGraph_of_term w
  have r := split_term w ((first W 0).num w)
  exact ((a.shape_at w r.1).pair ((Graft.array w a.tests r.1).pair
    (Graft.array w a.directories r.1) w) w).pair (a.active_at w r.1 (split_term w r.2).2) w

theorem slots_onto : Function.Surjective (slots a h) := by
  intro x
  obtain ⟨L,i,hi,hx⟩ := (index h _).mp x.property
  obtain ⟨r,rfl⟩ := a.onto L
  refine ⟨addr r 1 i,Subtype.ext ?_⟩
  simp [slots,addr,Position.Library.active,hi,hx]

theorem catalogue (w : TransitiveZF W) :
    ∃ C : Listing, (∀ i, C.term i = (indexing h).term (slots a h i)) ∧
      Position.CodedTests W N C := by
  obtain ⟨C,b,ix⟩ := Position.listing (linked a h)
  have r := split_term w ((first W 0).num w)
  have i := (split_term w r.2).2
  have o := Layout.constant (k := 1) w 1
  refine ⟨C,fun j => (b.eq j).trans (entry a h j).symm,?_,
    fun j => Position.Library.board (a.row j.unpair.1) 1,
    fun j => Position.Library.start (a.row j.unpair.1) 1 j.unpair.2.unpair.2,
    fun _ => connect 1,omegaGraph_of_term w (a.board_term w r.1 o),
    omegaGraph_of_term w (a.start_term w r.1 o i),?_,?_⟩
  · unfold Position.Indexed
    rw [ix]
    apply omegaGraph_of_term w
    apply Term.graph_by w
    exact a.index_at w r.1.lift o.lift i.lift ((first W 1).num w)
  · apply omegaGraph_of_term w
    apply Term.graph_by w
    exact half_term w ((first W 1).num w)
  intro j z m
  rw [Listing.tests,b.eq]
  exact at_test h _ 1 _ (z.1,C.answers j z) m

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
