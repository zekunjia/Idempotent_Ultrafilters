module

public import Idempotent_Ultrafilters.CollapseMass
public import Idempotent_Ultrafilters.CollapseMassSize
public import Idempotent_Ultrafilters.MassFull
public import Idempotent_Ultrafilters.MassRealizePairs
public import Idempotent_Ultrafilters.PureSite

/-! # Paired sites over intermediate models without an additional law hypothesis -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

theorem saturated_rows (h : TransitiveZF N) (cn : InternalChoice N)
    {v : Mixed.Family} (mv : family v ∈ N) (fv : Mixed.FreeOn (reals N) v) :
    ∃ H ∈ N, (∀ t, t ∈ H ↔ HeredSmall N t) ∧ ∃ B ∈ N, B ⊆ H ∧ ∃ w,
      Mass.Charge N (Mass.world N H) w ∧ Mass.Good N H (family v) B w ∧
        ∀ t ∈ H, Mass.Ready N H B w t → t ∈ B := by
  have free : FreeBase (reals N) v :=
    ⟨fv.subset,fv.univ,fv.empty,fv.upward,fv.inter,
      fun n => fv.upward (Pure.tail h fv n) (tail_mem_reals h n)
        (fun _ hx => Nat.le_of_lt hx)⟩
  obtain ⟨H,mh,her⟩ := hered_set h
  obtain ⟨B,mb,sub,w,hw,good,full⟩ := Mass.full_law h cn mh mv free
  exact ⟨H,mh,her,B,mb,sub,w,hw,good,full⟩

theorem paired_supply (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (nm : N.Countable) (cn : InternalChoice N)
    {v : Mixed.Family} (mv : family v ∈ N) (fv : Mixed.FreeOn (reals N) v) :
    PairedSite D ((site h e.height).ext G) N v := by
  obtain ⟨H,mh,her,B,mb,sub,w,hw,good,full⟩ := saturated_rows m.zf cn mv fv
  obtain ⟨L,lb,lr,ly,z,mz,rz⟩ := Mass.realize_atlas m.zf cn mh her mb sub hw good full
  have p := Mass.realize_paired m.zf nm mh mb sub hw good L lb lr ly mz rz
  let d := Mass.space m.zf mh mb hw
  obtain ⟨small,carrier⟩ := mass_size e h hc hg m cn mh her sub d rfl
  obtain ⟨C,dc,f,df,cov⟩ := mass_cover e h hc hg m cn d.site.inside carrier
  exact paired_of_atlas h hc m.base (e.part dc) dc df cov cn L (lb.symm ▸ small)
    (lb.symm ▸ mz) p

end Idempotent_Ultrafilters.Universe.Collapse
