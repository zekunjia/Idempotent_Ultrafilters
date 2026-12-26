module

public import Idempotent_Ultrafilters.OrderSiteBase
public import Idempotent_Ultrafilters.RawPair
public import Idempotent_Ultrafilters.RawClosed

/-! # Transporting end extensions through a generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace OrderSite

variable {A L : V} {G : Set (P M A)}

theorem Valid.upward (hv : Valid M A L) (h : TransitiveZF M)
    (hl : L ∈ M) (hs : M ⊆ N) : Valid N A L := by
  obtain ⟨B,hb,hs',ho,he⟩ := hv
  exact ⟨B,hs hb,hs',ho.upward h hb hl,he⟩

noncomputable def stages (G : Set (P M A)) := ZFSet.range (fun p : G => p.val.val)

theorem mem_stages : L ∈ stages G ↔ ∃ p ∈ G, p.val = L := by
  rw [stages,ZFSet.mem_range]
  exact ⟨fun ⟨p,hp⟩ => ⟨p.val,p.property,hp⟩,fun ⟨p,hp,e⟩ => ⟨⟨p,hp⟩,e⟩⟩

theorem stages_directed (hg : IsFilter G) :
    ∀ L ∈ stages G, ∀ K ∈ stages G, ∃ T ∈ stages G, Ends T L ∧ Ends T K := by
  intro L hl K hk
  obtain ⟨p,hp,rfl⟩ := mem_stages.mp hl
  obtain ⟨q,hq,rfl⟩ := mem_stages.mp hk
  obtain ⟨r,hr,e,f⟩ := hg.common hp hq
  exact ⟨_,mem_stages.mpr ⟨r,hr,rfl⟩,e,f⟩

theorem chain_directed {s : ℕ → P M A} (hs : ∀ i, s (i+1) ≤ s i) :
    let D := ZFSet.range (fun i => (s i).val)
    ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K := by
  have hm := antitone_nat_of_succ_le hs
  intro D L hl K hk
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hl
  obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hk
  exact ⟨_,ZFSet.mem_range.mpr ⟨max i j,rfl⟩,hm (le_max_left _ _),hm (le_max_right _ _)⟩

end OrderSite

end Idempotent_Ultrafilters.Universe
