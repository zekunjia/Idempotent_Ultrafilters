module

public import Idempotent_Ultrafilters.TransferExtraStage

/-! # Truth at the empty condition, and capture by one collapse row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem Site.forces_all {I : Type} [Preorder I] (S : Site M I) (h : TransitiveZF M)
    (hm : M.Countable) (p : I) {n : ℕ} (φ : Formula n) {v : Env n} (hv : ∀ i, v i ∈ M) :
    S.evaluate φ (fun i => S.standard (v i)) (S.code p) ↔
    ∀ G, S.GroundGeneric G → p ∈ G → φ.sat (S.ext G) v := by
  refine ⟨fun e _ hg hp => (S.standard_truth h hg φ hv).mpr ⟨p,hp,e⟩,fun u => ?_⟩
  have d := S.evaluate_iff (S.atoms h) φ (fun i => S.standard_mem h (hv i))
  apply (d p).mpr
  apply Assertion.regular
  intro q qp
  obtain ⟨G,hg,hq,_⟩ := S.generic_exists h hm q
  obtain ⟨r,hr,e⟩ := (S.standard_truth h hg φ hv).mp (u G hg (hg.1.upward hq qp))
  obtain ⟨t,_,tq,tr⟩ := hg.1.common hq hr
  exact ⟨t,tq,Assertion.stronger _ tr ((d r).mp e)⟩

namespace Collapse

variable {D : Set V} {K a b : V} {G : Set (P K)} {e : InaccessibleCut M D K}
  {h : TransitiveZF M}

/-- The first-order forcing test at the empty condition, with arbitrary
finite tuples of parameters in the specified small model. -/
def topTest (N : Set V) (K : V) {n : ℕ} (φ : Formula n) (v : Env n) :=
  ∃ (h : TransitiveZF N) (hk : K ∈ N),
    (site h hk).evaluate φ (fun i => (site h hk).standard (v i)) ∅

theorem Intermediate.top_iff (m : Intermediate e h G N) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {n : ℕ} (φ : Formula n) {v : Env n} (hv : ∀ i, v i ∈ N) :
    topTest N K φ v ↔ φ.sat ((site h e.height).ext G) v := by
  let S := site m.zf (m.base e.height)
  let p := (decode K).symm (start K)
  have ep : S.code p = ∅ := by
    change (decode K ((decode K).symm (start K))).val = ∅
    rw [Equiv.apply_symm_apply]
    rfl
  have te : topTest N K φ v ↔ S.evaluate φ (fun i => S.standard (v i)) (S.code p) := by
    rw [ep]
    exact ⟨fun ⟨_,_,e⟩ => e,fun r => ⟨m.zf,m.base e.height,r⟩⟩
  have sm := m.countable hm
  rw [te,S.forces_all m.zf sm p φ hv]
  obtain ⟨b,hb,d,hd,eu,ed,J,hJ,eJ⟩ := m.tail hc hg
  rw [← eJ]
  let T := site m.zf (m.base hd)
  have same {L} (hl : S.GroundGeneric L) : φ.sat (S.ext L) v ↔ φ.sat (T.ext J) v := by
    obtain ⟨R,hr,eq⟩ := replace_prefix e h hc m.base m.zf hb hd eu ed hl
    rw [← eq]
    exact T.weak_truth m.zf sm (site_homogeneous _ _) hr hJ φ hv
  obtain ⟨L,hL,hp,_⟩ := S.generic_exists m.zf sm p
  exact ⟨fun k => (same hL).mp (k L hL hp),fun t _ hl _ => (same hl).mpr t⟩

private theorem one_row {I : Type} [Preorder I] (U : Site N I) (hn : TransitiveZF N)
    {X : V} (mx : X ∈ N) (mk : ({X} : V) ∈ N) (u : Ports N X U.carrier)
    {F : Set I} (hf : U.GroundGeneric F) {Z : Set V} (hz : TransitiveZF Z) (eq : U.ext F = Z)
    (mk' : ({X} : V) ∈ Z) {H} (hh : (site hz mk').GroundGeneric H) :
    ∃ J, (site hn mk).GroundGeneric J ∧ (site hn mk).ext J = (site hz mk').ext H := by
  subst Z
  exact Wire.absorb U hn mx u hf hz mk mk' hh

theorem Intermediate.capture (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {x : V} (ha : a ∈ K)
    (xa : x ∈ (site h (h.transitive e.height ha)).ext (trace a G)) :
    ∃ X ∈ K, ∃ mk : ({X} : V) ∈ N, ∃ J,
      (site m.zf mk).GroundGeneric J ∧ (site m.zf mk).labels J ∈ (site h e.height).ext G ∧
      x ∈ (site m.zf mk).ext J := by
  obtain ⟨b,hb,ab,I,i,U,F,⟨A,ma,sub⟩,hf,eq⟩ := m.cofinal a ha
  obtain ⟨X,hx,xb,⟨u⟩⟩ := e.ports h hc ma hb
  have zf := stage_zf e h hg hb
  obtain ⟨d,md,eu,_,nd,hh,ee⟩ := remaining_rows h e.height
    (h.transitive e.height hb) (e.ordinal.subset_of_mem hb) hg zf
  have xd : X ∈ d := (ZFSet.mem_union.mp (show X ∈ b ∪ d by rwa [← eu])).resolve_left xb
  have incl : ({X} : V) ⊆ d := fun _ v => (ZFSet.mem_singleton.mp v).symm ▸ xd
  have mx := m.base (h.transitive e.height hx)
  have mk := insert_mem m.zf mx m.zf.empty
  have mk' := insert_mem zf (zf.transitive nd xd) zf.empty
  have ht := trace_generic zf nd mk' incl hh
  obtain ⟨J,hj,ej⟩ := one_row U m.zf mx mk (u.restrict m.base sub) hf zf eq mk' ht
  refine ⟨X,hx,mk,J,hj,?_,?_⟩
  · have r := (site m.zf mk).generic_mem m.zf hj.1
    rw [ej] at r
    rw [← ee]
    exact trace_subset zf nd mk' hh r
  · rw [ej]
    exact (site zf mk').includes zf ht.1 (stage_up e h hg ha hb ab xa)

theorem Intermediate.capture_real (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {x : Set ℕ} (hx : x ∈ reals ((site h e.height).ext G)) :
    ∃ X ∈ K, ∃ mk : ({X} : V) ∈ N, ∃ J,
      (site m.zf mk).GroundGeneric J ∧ (site m.zf mk).labels J ∈ (site h e.height).ext G ∧
      x ∈ reals ((site m.zf mk).ext J) := by
  obtain ⟨a,ha,xa⟩ := real_stage e h hc hg hx
  exact m.capture hc hg ha xa

end Collapse
end Idempotent_Ultrafilters.Universe
