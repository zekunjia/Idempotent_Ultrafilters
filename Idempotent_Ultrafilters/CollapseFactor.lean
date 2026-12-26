module

public import Idempotent_Ultrafilters.CollapseTail
public import Idempotent_Ultrafilters.RawProductExt
public import Idempotent_Ultrafilters.CollapsePerm
public import Idempotent_Ultrafilters.RealOrdinalHull

/-! # Exact tail factorization over every initial stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {K a b : V} {G : Set (P K)}

theorem tail_ext (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (eu : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (hg : (site h hk).GroundGeneric G)
    (hn : TransitiveZF ((site h ha).ext (trace a G)))
    (hm : b ∈ (site h ha).ext (trace a G)) :
    (site h hk).ext G = (site hn hm).ext (trace b G) := by
  obtain ⟨f,hf,eq⟩ := split h hk ha hb eu hd
  let T := (site h ha).prod (site h hb) h
  have ht := (site h hk).map_generic T h f hf hg
  obtain ⟨ea,eb⟩ := eq G hg.1
  have pe := (site h ha).prod_ext (site h hb) h ht
  rw [ea,eb] at pe
  exact ((site h hk).map_ext T h f hf hg).symm.trans (pe (site hn hm) (fun _ => rfl))

theorem stage_trace (h : TransitiveZF M) (hm : M.Countable)
    (hk : K ∈ M) (ha : a ∈ M) (hs : a ⊆ K) (hg : (site h hk).GroundGeneric G)
    {x : V} (hx : x ∈ (site h ha).ext (trace a G)) (φ : Formula 2) :
    family {A ∈ reals ((site h ha).ext (trace a G)) |
      φ.sat ((site h hk).ext G) (args x (real A))} ∈ (site h ha).ext (trace a G) := by
  obtain ⟨b,hb,eu,hd⟩ := complement h hk ha hs
  have tg := trace_generic h hk ha hs hg
  have hn := (site h ha).generic_extension h tg
  have hb' := (site h ha).includes h tg.1 hb
  have hc : ((site h ha).ext (trace a G)).Countable :=
    ((site h ha).names_countable hm).image _
  rw [tail_ext h hk ha hb eu hd hg hn hb']
  exact (site hn hb').weak_trace hn hc (site_homogeneous hn hb')
    (tail_generic h hk ha hb eu hd hg hn hb') hx φ

theorem family_captured {D : Set V} (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {U : Mixed.Family} (hu : family U ∈ realInner ((site h e.height).ext G)) :
    ∃ a ∈ K, ∀ b : V, ∀ hb : b ∈ K, a ⊆ b →
      let N := (site h (h.transitive e.height hb)).ext (trace b G)
      family (reals N ∩ U) ∈ N := by
  let S := site h e.height
  let W := S.ext G
  have hd := (top W (seedParams W) 0).mem (hull_expr (inner_hull hu))
  obtain ⟨x,hx,φ,he⟩ := pack_named (S.generic_extension h hg) seedParams.empty seedParams.pair hd
  obtain ⟨a,ha,hxa⟩ := parameter_stage e h hc hg hx
  refine ⟨a,ha,?_⟩
  intro b hb ab N
  have mb := h.transitive e.height hb
  have sub := trace_subset h e.height mb hg
  have eq : reals N ∩ U = {A ∈ reals N | φ.sat W (args x (real A))} := by
    ext A
    exact and_congr_right fun ha' => mem_family.symm.trans (he _ (sub ha'))
  rw [eq]
  exact stage_trace h hm e.height mb (e.ordinal.subset_of_mem hb) hg
    (stage_up e h hg ha hb ab hxa) φ

end Collapse

end Idempotent_Ultrafilters.Universe
