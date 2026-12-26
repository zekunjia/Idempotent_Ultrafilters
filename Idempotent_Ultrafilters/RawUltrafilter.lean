module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.RawReals
public import Idempotent_Ultrafilters.RawFilter
public import Idempotent_Ultrafilters.UniverseSumfree
public import Idempotent_Ultrafilters.UniverseExtension

/-! # Adjoining a selective ultrafilter by set forcing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {G : Set (Reservoir M)}

theorem Generic.ground (hg : Generic G) (h : TransitiveZF M) :
    (reservoirSite h).GroundGeneric G :=
  ⟨hg.1,fun t ht hd => hg.2 _ ⟨hd,t,ht,rfl⟩⟩

structure Adjoins (M N : Set V) (U : Mixed.Family) : Prop where
  zf : TransitiveZF N
  includes : M ⊆ N
  same : reals M = reals N
  added : family U ∈ N
  fresh : family U ∉ M
  selective : SelectiveOn N U
  nonidempotent : ¬ Mixed.IdempotentOn (reals N) U

theorem Adjoins.free {U : Mixed.Family} (ha : Adjoins M N U) : HasFree N :=
  ⟨U,ha.added,ha.selective.1⟩

theorem Generic.adjoins (hg : Generic G) (h : TransitiveZF M) (hc : DependentChoice M) :
    Adjoins M ((reservoirSite h).ext G) (genericFamily G) := by
  let S := reservoirSite h
  have hn := S.generic_extension h (hg.ground h)
  have he := reservoir_reals h hc (S.atoms h) hg (S.meets h (hg.ground h))
  refine ⟨hn,S.includes h hg.1,he,reservoir_family h hg.1,hg.new h,
    (selective_iff h hn he _).mp (hg.selective h),?_⟩
  rw [← he]
  exact hg.not_idempotent h

theorem adjoin (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G ∧ ((reservoirSite h).ext G).Countable ∧
      Adjoins M ((reservoirSite h).ext G) (genericFamily G) := by
  obtain ⟨G,hg,hp⟩ := exists_generic hm p
  exact ⟨G,hg,hp,((reservoirSite h).names_countable hm).image _,hg.adjoins h hc⟩

end Idempotent_Ultrafilters.Universe
