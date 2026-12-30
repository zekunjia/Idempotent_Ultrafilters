module

public import Idempotent_Ultrafilters.MassLedgerRecovery
public import Idempotent_Ultrafilters.CollapseMassSize

/-! # Size of the signal forcing in the full collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model

open ForcingName Collapse

variable {M N D : Set V} {K : V} {G : Set (P K)} (d : Model N)

/-- The codes for cylinders may use arbitrary hereditarily small sets.
The coordinates themselves range only over the supplied labels. -/
theorem size (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (her : ∀ t ∈ d.B, HeredSmall N t) :
    SmallSet ((site h e.height).ext G) d.B ∧
      SmallSet ((site h e.height).ext G) d.stage.site.carrier := by
  obtain ⟨H,mh,eq⟩ := hered_set m.zf
  have small := small_hered e h hc hg m (H := H) (fun t => (eq t).mp)
  have mj := coords_mem m.zf d.mb
  have map : Endomap N (decode N (coords N d.B)) := fun c => decode_term m.zf (Term.param mj) c
  obtain ⟨g,mg,func,graph⟩ := map.graph m.zf mh
  have sc : SmallSet ((site h e.height).ext G) d.stage.C := by
    apply small.of_cover ((site h e.height).generic_extension h hg) (m.sub hg mg) func
    intro A ha
    obtain ⟨c,cs,rfl⟩ := cylinder_code m.zf d.choice mj (hered_coords m.zf d.choice her)
      (mem_supported.mp ha).1
    exact ⟨c,(eq c).mpr cs,graph c ((eq c).mpr cs)⟩
  refine ⟨small_hered e h hc hg m her,small_streams e h hc hg m d.choice
    d.stage.alg.family sc ?_⟩
  intro s hs
  obtain ⟨p,rfl⟩ := (d.stage.site.elements s).mp hs
  exact ⟨(d.stage.unpack p).mem,(d.stage.unpack p).stream.1,(d.stage.unpack p).stream.2.1⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model
