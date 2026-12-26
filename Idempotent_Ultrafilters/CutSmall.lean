module

public import Idempotent_Ultrafilters.CutSmallOrdinal
public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.InaccessibleCut
public import Idempotent_Ultrafilters.CollapseEnumerates

/-!
# Every set in the inaccessible core becomes countable

Restrict an ambient choice graph to the given inner family and its
union before applying closure. This supplies choice inside the core.
An internal well-order then gives a covering graph on an inner ordinal,
so the collapse supplies the required countable enumeration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M D : Set V} {K X Y : V}

theorem InaccessibleCut.core_choice (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) : InternalChoice D := by
  intro B hb hn
  obtain ⟨f,hf,hu,he⟩ := hc B (e.part hb) hn
  have hub := e.core.unions _ hb
  obtain ⟨g,hg,eg⟩ := relation_set h (e.part hb) (e.part hub)
    (R := fun b x => ZFSet.pair b x ∈ f)
    ((Term.param hf).relation (first M 1) (first M 0).weaken h)
  have sub : g ⊆ f := by
    intro z hz
    obtain ⟨_,_,_,_,p,rfl⟩ := (eg z).mp hz
    exact p
  have funG : Functional g := fun _ _ _ hy hz => hu (sub hy) (sub hz)
  have inner : g ∈ D := by
    apply e.closed B hb g hg funG
    intro z hz
    obtain ⟨b,hb',x,hx,_,rfl⟩ := (eg z).mp hz
    exact ⟨b,hb',x,e.core.transitive hub hx,rfl⟩
  refine ⟨g,inner,funG,fun b hb' => ?_⟩
  obtain ⟨x,hx,p⟩ := he b hb'
  exact ⟨x,hx,(eg _).mpr ⟨b,hb',x,ZFSet.mem_sUnion.mpr ⟨b,hb',hx⟩,p,rfl⟩⟩

theorem SmallSet.of_cover (h : TransitiveZF M) (hs : SmallSet M Y)
    {f : V} (hf : f ∈ M) (hu : Functional f)
    (he : ∀ x ∈ X, ∃ i ∈ Y, ZFSet.pair i x ∈ f) : SmallSet M X := by
  obtain ⟨g,hg,hv,ht⟩ := hs
  have comp : Endomap M (fun u => applyGraph f (applyGraph g u)) :=
    fun t => (Term.param hf).app ((Term.param hg).app t h (fun _ _ => hv)) h (fun _ _ => hu)
  obtain ⟨r,hr,hr',p⟩ := comp.graph h h.infinity
  refine ⟨r,hr,hr',fun x hx => ?_⟩
  obtain ⟨i,hi,hix⟩ := he x hx
  obtain ⟨n,hn⟩ := ht i hi
  have hit := p _ (nat_mem_omega n)
  rw [hv.apply_eq hn,hu.apply_eq hix] at hit
  exact ⟨n,hit⟩

namespace Collapse

theorem core_small (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    {G : Set (P K)} (hg : (site h e.height).GroundGeneric G) {X : V} (hx : X ∈ D) :
    SmallSet ((site h e.height).ext G) X := by
  obtain ⟨L,hl,ho⟩ := (e.core_choice h hc).wellOrder e.core hx
  obtain ⟨o,hm,hord,f,hf,hu,cover⟩ := ho.ordinal_cover e.core hx hl
  have hs := collapses h e.height hg ((e.ordinals o).mpr ⟨hm,hord⟩)
  have hn := (site h e.height).generic_extension h hg
  exact hs.of_cover hn ((site h e.height).includes h hg.1 (e.part hf)) hu cover

end Collapse

end Idempotent_Ultrafilters.Universe
