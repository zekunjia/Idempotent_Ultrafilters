module

public import Idempotent_Ultrafilters.OrderCount
public import Idempotent_Ultrafilters.OrderSiteExtend

/-! # Prescribing a point in a countable partial well-order -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

variable {M : Set V} {A a : V}

/-- Apply the unrestricted extension lemma with ambient set equal to
the old field enlarged by just the prescribed point. Every resulting
field is covered by the same internal enumeration of this bound. -/
theorem extendQ (h : TransitiveZF M) (ha : A ∈ M) (p : Q M A) (hx : a ∈ A) :
    ∃ q ≤ p, ZFSet.pair a a ∈ q.val.val := by
  obtain ⟨B,hb,hs,ho,he,hm⟩ := p.property
  let D := insert a B
  have hd : D ∈ M := insert_mem h (h.transitive ha hx) hb
  have hda : D ⊆ A := by
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzb
    · exact hx
    · exact hs hzb
  have hv : Valid M D p.val.val := ⟨B,hb,fun _ hz => ZFSet.mem_insert_of_mem _ hz,ho,he⟩
  obtain ⟨q,hq,hqa⟩ := extend h hd (P.mk _ ⟨p.val.mem,hv⟩) (ZFSet.mem_insert a B)
  rw [P.le_iff,P.val_mk] at hq
  obtain ⟨C,hc,hcd,ho',he'⟩ := q.valid
  obtain ⟨f,hf,hu,hcover⟩ := SmallSet.insert h hm (h.transitive ha hx)
  have hshort : Short M A q.val := ⟨C,hc,fun _ hz => hda (hcd hz),ho',he',
    f,hf,hu,fun z hz => hcover z (hcd hz)⟩
  refine ⟨condition _ q.mem hshort,?_,?_⟩
  · rwa [leQ_iff,condition_code]
  · rwa [condition_code]

end Idempotent_Ultrafilters.Universe.OrderSite
