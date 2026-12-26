module

public import Idempotent_Ultrafilters.SeedCodeDef
public import Idempotent_Ultrafilters.SeedCodeUnique

/-! # Every allowed parameter is coded by one ordinal tree and one real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

namespace SeedCode

variable {w t x u v : V}

theorem Cert.merge (hu : Cert M u) (hv : Cert M v) : Cert M (u ∪ v) := by
  intro z hz
  rcases ZFSet.mem_union.mp hz with e|e
  · obtain ⟨p,hp,r,hr,a,ha,eq,hs⟩ := hu z e
    exact ⟨p,hp,r,hr,a,ha,eq,hs.mono (fun _ _ _ h => ZFSet.mem_union.mpr (Or.inl h))⟩
  · obtain ⟨p,hp,r,hr,a,ha,eq,hs⟩ := hv z e
    exact ⟨p,hp,r,hr,a,ha,eq,hs.mono (fun _ _ _ h => ZFSet.mem_union.mpr (Or.inr h))⟩

theorem append (h : TransitiveZF M) (hw : w ∈ M) (ht : t ∈ M) (hx : x ∈ M)
    (hu : u ∈ M) (hc : Cert M u) (hs : Step M (Lists u) w t x) : SeedCode M w t x := by
  let D := insert (record w t x) u
  have inc : ∀ p r a, Lists u p r a → Lists D p r a :=
    fun _ _ _ he => ZFSet.mem_insert_of_mem _ he
  refine ⟨D,insert_mem h (record_mem h hw ht hx) hu,ZFSet.mem_insert _ _,?_⟩
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl|he
  · exact ⟨w,hw,t,ht,x,hx,rfl,hs.mono inc⟩
  · obtain ⟨p,hp,r,hr,a,ha,eq,hs⟩ := hc z he
    exact ⟨p,hp,r,hr,a,ha,eq,hs.mono inc⟩

theorem join (h : TransitiveZF M) {p q a b : V} {A B : Set ℕ}
    (hp : p ∈ M) (hq : q ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (hA : A ∈ reals M) (hB : B ∈ reals M)
    (hl : SeedCode M p (real A) a) (hr : SeedCode M q (real B) b) :
    SeedCode M (ZFSet.pair (nat 2) (ZFSet.pair p q)) (real (zip A B)) (ZFSet.pair a b) := by
  obtain ⟨u,hu,ha',cu⟩ := hl
  obtain ⟨v,hv,hb',cv⟩ := hr
  have hs := h.unions _ (h.pairing _ hu _ hv)
  rw [ZFSet.sUnion_pair] at hs
  exact append h (ordered_mem h (nat_mem_model h 2) (ordered_mem h hp hq))
    (zip_mem h hA hB) (ordered_mem h ha hb) hs (cu.merge cv) (Or.inr (Or.inr
      ⟨p,hp,q,hq,a,ha,b,hb,A,hA,B,hB,rfl,rfl,rfl,
        ZFSet.mem_union.mpr (Or.inl ha'),ZFSet.mem_union.mpr (Or.inr hb')⟩))

theorem empty_cert : Cert M ∅ := fun _ h => (ZFSet.notMem_empty _ h).elim

end SeedCode

theorem seedCode_exists (h : TransitiveZF M) {x : V} (hx : x ∈ M ∩ seedParams M) :
    ∃ w ∈ M, ∃ X ∈ reals M, SeedCode M w (real X) x := by
  let T := {y ∈ M | ∃ w ∈ M, ∃ X ∈ reals M, SeedCode M w (real X) y}
  have ord (z : V) (hz : z ∈ M) (ho : z.IsOrdinal) : z ∈ T := by
    have hw := ordered_mem h (nat_mem_model h 0) hz
    have ht : real ∅ ∈ M := by rw [real_empty]; exact h.empty
    exact ⟨hz,_,hw,∅,ht,SeedCode.append h hw ht hz h.empty SeedCode.empty_cert (Or.inl ⟨rfl,ho⟩)⟩
  have bits (A : Set ℕ) (ha : A ∈ reals M) : real A ∈ T := by
    have hw := ordered_mem h (nat_mem_model h 1) (nat_mem_model h 0)
    exact ⟨ha,_,hw,A,ha,SeedCode.append h hw ha ha h.empty SeedCode.empty_cert
      (Or.inr (Or.inl ⟨rfl,rfl,real_subset_omega A⟩))⟩
  have pair : ∀ a ∈ T, ∀ b ∈ T, ZFSet.pair a b ∈ T := by
    rintro a ⟨ha,p,hp,A,hA,hl⟩ b ⟨hb,q,hq,B,hB,hr⟩
    have hw := ordered_mem h (nat_mem_model h 2) (ordered_mem h hp hq)
    exact ⟨ordered_mem h ha hb,_,hw,_,SeedCode.zip_mem h hA hB,
      SeedCode.join h hp hq ha hb hA hB hl hr⟩
  exact (seedParams.least h ord bits pair hx).2

end Idempotent_Ultrafilters.Universe
