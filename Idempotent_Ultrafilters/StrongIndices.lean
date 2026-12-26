module

public import Idempotent_Ultrafilters.StrongSize
public import Idempotent_Ultrafilters.StrongUnion

/-! # Bounding the set of predecessor layers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K X Y a b : V}

open Hierarchy

theorem preceding (h : TransitiveZF M) (hx : Layer M X) (lo : layerIndex X ∈ K) :
    ∃ F ∈ M, BelowSize M K F ∧ ∀ T, T ∈ F ↔ T ∈ X ∧ Layer M T := by
  obtain ⟨F,hf,ep⟩ := (layer_def (first M 0)).separate h (hx.mem h)
  obtain ⟨r,hr,er⟩ := hx.index_graph h
  obtain ⟨f,hm,em⟩ := relation_set h (layerIndex_mem h (hx.mem h)) hf
    (R := fun i T => ZFSet.pair T i ∈ r)
    ((Term.param hr).relation (first M 0).weaken (first M 1) h)
  have spec (i T) (hi : ZFSet.pair i T ∈ f) : Layer M T ∧ layerIndex T = i := by
    obtain ⟨j,_,U,_,e,eq⟩ := (em _).mp hi
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ((er _ _).mp e).2
  refine ⟨F,hf,⟨_,lo,_,hm,?_,?_⟩,ep⟩
  · intro i T U a b
    exact (spec i T a).1.index_injective (spec i U b).1 h
      ((spec i T a).2.trans (spec i U b).2.symm)
  intro T ht
  obtain ⟨te,tl⟩ := (ep _).mp ht
  have hi := tl.index_strict h te
  exact ⟨_,hi,(em _).mpr ⟨_,hi,_,ht,(er _ _).mpr ⟨te,tl,rfl⟩,rfl⟩⟩

theorem StrongLimit.small_layer (e : StrongLimit M K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hx : Layer M X) (lo : layerIndex X ∈ K) :
    BelowSize M K X := by
  induction X using ZFSet.inductionOn with
  | h X ih =>
    obtain ⟨F,hf,fs,ef⟩ := preceding h hx lo
    have sb := e.small_union h hc hf fs (by
      intro T ht
      obtain ⟨tx,tl⟩ := (ef _).mp ht
      exact ih T tx tl (e.ordinal.subset_of_mem lo (tl.index_strict h tx)))
    apply e.power h sb (hx.mem h)
    intro y hy z hz
    obtain ⟨T,ht,hl,he⟩ := hx.predecessor h (ZFSet.mem_sUnion.mpr ⟨y,hy,hz⟩)
    exact ZFSet.mem_sUnion.mpr ⟨T,(ef _).mpr ⟨ht,hl⟩,he⟩

end Idempotent_Ultrafilters.Universe
