module

public import Idempotent_Ultrafilters.StrongSeparation
public import Idempotent_Ultrafilters.LeastRealModel

/-! # Separation over the least real and ordinal preserving inner model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

theorem least_extension (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (n : LeastRealModel ((site h e.height).ext G) N)
    {F : Set (Reservoir N)} (hf : Generic F) :
    let A := (reservoirSite n.zf).ext F
    A.Countable ∧ Adjoins N A (genericFamily F) ∧ DependentChoice A ∧ Cover A ∧
      HasFree A ∧ ¬ HasIdempotent A ∧ ¬ OrdersReals A := by
  let W := (site h e.height).ext G
  have mo := models e h hc hg
  have count : W.Countable := ((site h e.height).names_countable hm).image _
  have sub := n.least _ (RealModel.inner mo.outer)
  have cm := n.dependent mo.outer (mo.choice.dependentChoice mo.outer)
  obtain ⟨H,hh,_⟩ := exists_generic (count.mono (realInner.subset W))
    ⟨univ,univ_real mo.lower,infinite_univ⟩
  have no := descend_exclusion n.zf mo.lower cm mo.dependent sub
    (n.same.trans mo.reals_eq.symm) hh (no_idempotent e h hm hc hg _ hh) hf
  have adj := hf.adjoins n.zf cm
  have cov := (reservoirSite n.zf).preserve_cover n.zf (hf.ground n.zf) n.cover
  exact ⟨((reservoirSite n.zf).names_countable (count.mono n.sub)).image _,
    adj,hf.dc n.zf cm,cov,adj.free,no,(cov.no_order adj.zf no).2⟩

end Idempotent_Ultrafilters.Universe.Collapse
