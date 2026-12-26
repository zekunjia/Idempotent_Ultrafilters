module

public import Idempotent_Ultrafilters.SampleCardGood

/-! # Evaluation of a settled option in a generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
    {z L r : V} {H : Set I} {p : I} {k : ℕ}

private theorem settled_truth (h : TransitiveZF B) (hg : S.GroundGeneric H) (hp : p ∈ H)
    {T : V} (ht : T ∈ B) (e : S.Settled T (S.code p)) :
    S.code p ∈ S.down T ↔ ∃ q ∈ H, S.code q ∈ T := by
  obtain ⟨b,hb⟩ := (S.settled_iff T p).mp e
  rw [(hg.says_iff h ht b).mp ⟨p,hp,hb⟩]
  cases b with
  | true => exact iff_of_true hb rfl
  | false => exact iff_of_false (hb p le_rfl) Bool.false_ne_true

/-- The option used in the filter reads the mask, the global sign,
and the agreement between the yes answer and the indicated row digit. -/
theorem Good.truth (good : Good N z L r) (h : TransitiveZF B) (mz : z ∈ B) (ml : L ∈ B)
    (hg : S.GroundGeneric H) (hp : p ∈ H) (e : S.code p = option r k) :
    (option r k ∈ S.down (mask N z r) ↔ pos r ∈ N.row H z) ∧
    (option r k ∈ S.down L ↔ ∃ q ∈ H, S.code q ∈ L) ∧
    (Win N r (option r k) ↔ (SampleNames.Hit S H N.yes (name r) ↔
      col r ∈ N.row H (name r))) := by
  have ready := good.2.2.2 k
  rw [← e] at ready ⊢
  obtain ⟨mask',sign,ans,dig⟩ := ready
  have mn := h.transitive N.labels_mem good.2.1
  have region {T a : V} (mt : T ∈ B) (ma : a ∈ B) (et : S.Settled (S.region T a) (S.code p)) :
      S.code p ∈ S.down (S.region T a) ↔ SampleNames.Hit S H T a := by
    rw [settled_truth h hg hp (S.region_mem h mt ma) et]
    simp only [S.code_region,SampleNames.Hit]
  exact ⟨region N.rows_mem (ordered_mem h mz (nat_mem_model h _)) mask',
    settled_truth h hg hp ml sign,iff_congr (region N.yes_mem mn ans)
      (region N.rows_mem (ordered_mem h mn (nat_mem_model h _)) dig)⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
