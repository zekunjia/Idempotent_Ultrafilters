module

public import Idempotent_Ultrafilters.LawRegularWords
public import Idempotent_Ultrafilters.CollapseDyadic

/-!
# Regularity for arbitrary coded prefix laws in the collapse

Only the real coding the cylinder weights must be available in the
model. Neither an enumeration of the model nor a realization of the
sample space is required as an additional parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem readable_law (ν : Dyadic.CantorLaw) : ReadableLaw (Dyadic.weights ν) (Dyadic.code ν) := by
  intro N hn cn mν H mh
  obtain ⟨v,hv,hw⟩ := Dyadic.lift_charge hn cn mh mν
  exact ⟨v,hv,Dyadic.reads_weights (B := ∅) mh rfl rfl hw⟩

theorem inner_law (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := realInner W
    ∀ ν, Dyadic.code ν ∈ reals N → ∀ A, family A ∈ N → Dyadic.Weighted N A (Dyadic.weights ν) := by
  intro W N ν mν
  exact inner_weighted e h hm hc hg (readable_law ν)
    ((models e h hc hg).reals_eq ▸ mν)

theorem over_reals_law (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := RelativeL.overReals ((site h e.height).ext G)
    ∀ ν, Dyadic.code ν ∈ reals N → ∀ A, family A ∈ N → Dyadic.Weighted N A (Dyadic.weights ν) := by
  intro N ν mν A ma
  have mo := models e h hc hg
  have n := RelativeL.least_reals mo.outer
  have eq := mo.reals_eq.trans n.same.symm
  have r := inner_law e h hm hc hg ν (eq.symm ▸ mν) A (n.least _ (RealModel.inner mo.outer) ma)
  exact r.transfer mo.lower n.zf eq

end Idempotent_Ultrafilters.Universe.Collapse
