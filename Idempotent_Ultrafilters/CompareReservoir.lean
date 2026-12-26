module

public import Idempotent_Ultrafilters.MathiasCollapse
public import Idempotent_Ultrafilters.RawUltrafilter

/-!
# Selective reservoirs inside a later collapse

At a bounded stage the entire carrier of the reservoir forcing has
a name in the inaccessible core. The full collapse can therefore
supply a generic reservoir filter containing a specified infinite set.
Its extension lies inside the full collapse and has the same reals
as the bounded stage.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

theorem selective_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (_hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ A ∈ reals B, A.Infinite → ∃ F : Set (Reservoir B), Generic F ∧
      (reservoirSite (stage_zf e h hg ha)).ext F ⊆ W ∧ A ∈ genericFamily F ∧
      Adjoins B ((reservoirSite (stage_zf e h hg ha)).ext F) (genericFamily F) := by
  intro B W A hA hi
  let S := site h (h.transitive e.height ha)
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have sub := trace_subset h e.height (h.transitive e.height ha) hg
  have hw := (site h e.height).generic_extension h hg
  have hd := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have hb := stage_zf e h hg ha
  have dc := (S.full_choice h tg.1 hb hc).dependentChoice hb
  let T := reservoirSite hb
  have core : S.CoreValue D (trace a G) T.carrier := by
    apply S.core_real_family e h (e.carrier h ha) tg T.inside
    intro z hz
    obtain ⟨p,rfl⟩ := (T.elements _).mp hz
    exact ⟨p.val,rfl⟩
  let p : Reservoir B := ⟨A,hA,hi⟩
  obtain ⟨F,hf,hp,_,hs⟩ := S.generic_over_stage e h (e.carrier h ha) tg hw sub
    (fun _ hx => core_small e h hc hg hx) hd T core p
  have gen := generic_over hb hf.1 hf.2
  exact ⟨F,gen,hs,⟨p,hp,rfl⟩,gen.adjoins hb dc⟩

end Idempotent_Ultrafilters.Universe.Collapse
