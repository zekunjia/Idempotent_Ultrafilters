module

public import Idempotent_Ultrafilters.RawPreimage
public import Idempotent_Ultrafilters.RawRepresent
public import Idempotent_Ultrafilters.RawLocalize
public import Idempotent_Ultrafilters.UniverseEnum

/-! # One name for free idempotents on every generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set

variable {h : TransitiveZF M} {x : V}

def UniformIdempotent (h : TransitiveZF M) (x : V) : Prop :=
  x ∈ M ∧ ∀ G, Generic G →
    (reservoirSite h).value G x = family (readFamily h x G) ∧ GoodAt h x G

theorem UniformIdempotent.exists_in (e : UniformIdempotent h x) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) : HasIdempotent ((reservoirSite h).ext G) := by
  obtain ⟨he,hf,hi⟩ := e.2 G hg
  have hv := ((reservoirSite h).mem_ext G _).mpr ⟨x,e.1,he⟩
  unfold HasIdempotent
  rw [← (hg.adjoins h hc).same]
  exact ⟨_,hv,hf,hi⟩

theorem uniformize (hc : DependentChoice M) (hx : x ∈ M) {p : Reservoir M}
    (hp : ∀ H, Generic H → p ∈ H → GoodAt h x H) :
    ∃ y, UniformIdempotent h y := by
  obtain ⟨f,hf,hi,he⟩ := enumerate_real h p.mem p.inf
  have push (G : Set (Reservoir M)) (hg : Generic G) :=
    push_generic h hf hi.injective hg
  have ht := (OpenTest.read h hx ((first M 0).toReal h)).premap h hf push
  obtain ⟨y,hy,hval⟩ := represent h
    (Q := fun A G => A ∈ readFamily h x (pushed f G)) ht
  refine ⟨y,hy,fun G hg => ?_⟩
  have inc : p ∈ pushed f G := by
    change f ⁻¹' p.val ∈ genericFamily G
    have e : f ⁻¹' p.val = univ := eq_univ_of_forall fun i => by
      rw [← he]
      exact mem_range_self i
    rw [e]
    exact (hg.free h).univ
  have eq : (reservoirSite h).value G y = family (readFamily h x (pushed f G)) := by
    rw [hval G hg]
    congr 1
    exact Set.ext fun _ => and_iff_right_of_imp
      (fun ha => readFamily_subset h hc hx (push G hg) ha)
  have same : readFamily h y G = readFamily h x (pushed f G) := by
    ext A
    change real A ∈ (reservoirSite h).value G y ↔ _
    rw [eq,mem_family]
  unfold GoodAt
  rw [same]
  exact ⟨eq,hp _ (push G hg) inc⟩

theorem uniform_iff (h : TransitiveZF M) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) :
    HasIdempotent ((reservoirSite h).ext G) ↔ ∃ x, UniformIdempotent h x := by
  constructor
  · rintro ⟨U,hu,hf,hi⟩
    obtain ⟨x,hx,_,_,_,hp⟩ := localize h hc hg hu hf hi
    exact uniformize hc hx hp
  · exact fun ⟨_,he⟩ => he.exists_in hc hg

theorem generic_invariance (h : TransitiveZF M) (hc : DependentChoice M)
    {G H : Set (Reservoir M)} (hg : Generic G) (hh : Generic H) :
    HasIdempotent ((reservoirSite h).ext G) ↔ HasIdempotent ((reservoirSite h).ext H) :=
  (uniform_iff h hc hg).trans (uniform_iff h hc hh).symm

end Idempotent_Ultrafilters.Universe
