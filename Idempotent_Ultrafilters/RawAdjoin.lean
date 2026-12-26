module

public import Idempotent_Ultrafilters.RawDC
public import Idempotent_Ultrafilters.OrderTransfer

/-! # A real-preserving extension by one selective ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem reservoir_closed (h : TransitiveZF M) : (reservoirSite h).Closed := by
  intro s hs hd
  obtain ⟨B,hb,hi,he⟩ := diagonal h (s := fun i => (s i).val) hs (fun i => (s i).inf) hd
  exact ⟨⟨B,hb,hi⟩,he⟩

theorem Generic.dc (h : TransitiveZF M) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) :
    DependentChoice ((reservoirSite h).ext G) :=
  (reservoirSite h).preserves_dc h hc (reservoir_closed h) (hg.ground h)

theorem selective_extension (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G ∧
      ∃ N : Set V, N.Countable ∧ Adjoins M N (genericFamily G) ∧ DependentChoice N ∧
        (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧
        (Cover M → Cover N) ∧ (InternalChoice M → InternalChoice N) ∧
        (∀ K, TransitiveZF K → M ⊆ K → family (genericFamily G) ∈ K → N ⊆ K) := by
  obtain ⟨G,hg,hp,hn,ha⟩ := adjoin h hm hc p
  let S := reservoirSite h
  refine ⟨G,hg,hp,S.ext G,hn,ha,hg.dc h hc,S.ordinals h hg.1,
    S.preserve_cover h (hg.ground h),S.full_choice h hg.1 ha.zf,?_⟩
  intro K hk hsub hu
  apply S.minimal h hk hsub
  have e : S.labels G = family (genericFamily G) := by
    apply ZFSet.ext
    intro z
    rw [Site.labels,ZFSet.mem_range,mem_family_iff]
    exact ⟨fun ⟨q,eq⟩ => ⟨_,⟨q.val,q.property,rfl⟩,eq⟩,
      fun ⟨_,⟨q,hq,rfl⟩,eq⟩ => ⟨⟨q,hq⟩,eq⟩⟩
  change S.labels G ∈ K
  rwa [e]

end Idempotent_Ultrafilters.Universe
