module

public import Idempotent_Ultrafilters.CollapseAbsorb

/-! # Uniform truth in the collapse above a Mathias real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem mathias_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K)
    {H : Set (Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)))}
    (hh : (Mathias.site (stage_zf e h hg ha)).GroundGeneric H)
    (hy : Mathias.path H ∈ reals ((site h e.height).ext G)) :
    let N := (Mathias.site (stage_zf e h hg ha)).ext H
    ∀ φ : Formula 2, ∀ x ∈ N, ∀ y ∈ N, possible N K φ x y ↔
      φ.sat ((site h e.height).ext G) (args x y) := by
  intro N φ x hx y hy'
  obtain ⟨b,hb,_,⟨I,ord,U,F,hs,hf,ef⟩,d,hd,eu,ed,hw,ht,et⟩ :=
    mathias_factor e h hc hg ha hh hy
  let S := site h (h.transitive e.height ha)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  let T := Mathias.site (stage_zf e h hg ha)
  have hn : TransitiveZF N := T.generic_extension (stage_zf e h hg ha) hh
  have sub : M ⊆ N := (S.includes h ag.1).trans (T.includes (stage_zf e h hg ha) hh.1)
  have sn : N.Countable := (T.names_countable ((S.names_countable hm).image _)).image _
  obtain ⟨J,hJ,eJ⟩ := absorb_small e h hc sub hn hb hd eu U hs hf
    (stage_zf e h hg hb) ef hw ht
  obtain ⟨L,hL,_⟩ := (site hn (sub e.height)).generic_exists hn sn ((decode K).symm (start K))
  obtain ⟨R,hR,eR⟩ := replace_prefix e h hc sub hn hb hd eu ed hL
  rw [possible_iff hn sn (sub e.height) hL φ hx hy',← eR,← et,← eJ]
  exact (site hn (sub hd)).weak_truth hn sn (site_homogeneous hn (sub hd)) hR hJ φ
    (a := args x y) (Definable.cons_mem hy' (fun _ => hx))

end Collapse

end Idempotent_Ultrafilters.Universe
