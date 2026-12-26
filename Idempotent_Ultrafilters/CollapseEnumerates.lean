module

public import Idempotent_Ultrafilters.CollapseExtend
public import Idempotent_Ultrafilters.InnerCover

/-! # Enumerations in the full generic extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {K X : V} {G : Set (P K)}

theorem collapses (h : TransitiveZF M) (hk : K ∈ M)
    (hg : (site h hk).GroundGeneric G) (hx : X ∈ K) :
    SmallSet ((site h hk).ext G) X := by
  let S := site h hk
  have hn := S.generic_extension h hg
  have hx' := S.includes h hg.1 (h.transitive hk hx)
  have hm := hn.unions _ (S.generic_mem h hg.1)
  let U := ZFSet.sUnion (ZFSet.range (fun p : G => (decode K p.val).val))
  have mem (z : V) : z ∈ U ↔ ∃ p ∈ G, z ∈ (decode K p).val := by
    unfold U
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨q,hq,hz⟩
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hq
      exact ⟨p,hp,hz⟩
    · rintro ⟨p,hp,hz⟩
      exact ⟨_,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,hz⟩
  have funU : Functional U := by
    intro i a b ha hb
    obtain ⟨p,hp,e⟩ := (mem _).mp ha
    obtain ⟨q,hq,f⟩ := (mem _).mp hb
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    exact (decode K r).graph (rp e) (rq f)
  obtain ⟨f,hf,ef⟩ := relation_set hn hn.infinity hx'
    (R := fun i y => ZFSet.pair (ZFSet.pair X i) y ∈ U)
    ((Term.param hm).relation ((Term.param hx').pair (first _ 1) hn) (first _ 0).weaken hn)
  refine ⟨f,hf,?_,?_⟩
  · intro i a b ha hb
    obtain ⟨j,_,y,_,e,eq⟩ := (ef _).mp ha
    obtain ⟨j',_,y',_,g,eq'⟩ := (ef _).mp hb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq'
    exact funU e g
  · intro y hy
    obtain ⟨p,hp,i,hi,hiy⟩ := hit h hk hg hx hy
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    exact ⟨n,(ef _).mpr ⟨_,hi,_,hy,(mem _).mpr ⟨p,hp,hiy⟩,rfl⟩⟩

end Collapse

end Idempotent_Ultrafilters.Universe
