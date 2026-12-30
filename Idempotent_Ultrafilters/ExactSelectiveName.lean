module

public import Idempotent_Ultrafilters.LeastUltrafilter
public import Idempotent_Ultrafilters.RawReduction

/-! # Simultaneous normalization of endpoint names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

/-- Remove non-real members of the value without changing either endpoint.
The same ground name works in every generic extension. -/
theorem EndpointName.normalized {h : TransitiveZF M} {x : V} (e : EndpointName h x) :
    ∃ y, EndpointName h y ∧ UniformIdempotent h y ∧
      ∀ G, Generic G → (reservoirSite h).value G y = family (readFamily h x G) := by
  obtain ⟨y,hy,ev⟩ := represent h (Q := fun A G => A ∈ readFamily h x G)
    (OpenTest.read h e.inside ((Universe.first M 0).toReal h))
  have value (G) (hg : Generic G) :
      (reservoirSite h).value G y = family (readFamily h x G) := by
    rw [ev G hg]
    exact congrArg family (Set.ext fun _ =>
      and_iff_right_of_imp fun ha => (e.free G hg).subset ha)
  have eq (G) (hg : Generic G) : readFamily h y G = readFamily h x G := by
    ext A
    change real A ∈ (reservoirSite h).value G y ↔ _
    rw [value G hg,mem_family]
  refine ⟨y,⟨hy,?_,?_,?_,?_⟩,⟨hy,?_⟩,value⟩
  · intro G hg
    rw [eq G hg]
    exact e.free G hg
  · intro G hg
    rw [eq G hg]
    exact e.idem G hg
  · intro G hg
    rw [eq G hg]
    exact e.first G hg
  · intro G hg
    rw [eq G hg]
    exact e.last G hg
  · intro G hg
    unfold GoodAt
    rw [eq G hg]
    exact ⟨value G hg,e.free G hg,e.idem G hg⟩

namespace Collapse

open RelativeL

/-- From an idempotent in one generic extension of the least real model,
obtain one name whose full value in every extension is a free idempotent
with both binary endpoint images equal to the generic ultrafilter. -/
theorem endpoint_over_reals {D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    (∃ F : Set (Reservoir N), Generic F ∧ HasIdempotent ((reservoirSite n.zf).ext F)) →
      ∃ y, EndpointName n.zf y ∧ UniformIdempotent n.zf y := by
  intro N n
  rintro ⟨F,hf,hi⟩
  have hr : RecoversAll n.zf F := by
    intro u mu fu
    obtain ⟨g,mg,_,fin,proj⟩ := least_over_reals e h hm hc hg F hf u mu fu
    exact ⟨g,mg,fin,proj⟩
  have mo := models e h hc hg
  obtain ⟨x,hx⟩ := hr.endpoint (n.dependent mo.outer (mo.choice.dependentChoice mo.outer)) hf hi
  obtain ⟨y,hy,unif,_⟩ := hx.normalized
  exact ⟨y,hy,unif⟩

end Collapse

end Idempotent_Ultrafilters.Universe
