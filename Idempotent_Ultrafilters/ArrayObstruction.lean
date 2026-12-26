module

public import Idempotent_Ultrafilters.ArraySection
public import Idempotent_Ultrafilters.CollapseOverReals

/-! # Coherent panels with definable positive occurrences force an idempotent -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

theorem Ready.produces (a : Ready R G) (h : TransitiveZF M) (dc : DependentChoice M)
    (c : Coherent R) (g : Generic G) (d : Recorded M R) :
    HasIdempotent ((reservoirSite h).ext G) := by
  obtain ⟨x,hx,hv⟩ := d.value h
  unfold HasIdempotent
  rw [← (g.adjoins h dc).same]
  exact ⟨_,((reservoirSite h).mem_ext G _).mpr ⟨x,hx,hv G g⟩,a.free h c g,
    a.idempotent h dc c g d⟩

theorem Rich.obstruction (r : Rich M R) (h : TransitiveZF M) (hc : M.Countable)
    (dc : DependentChoice M) (c : Coherent R)
    (n : ∀ F, Generic F → ¬ HasIdempotent ((reservoirSite h).ext F)) :
    ¬ Recorded M R := by
  obtain ⟨F,g,_,a⟩ := r.generic hc ⟨univ,univ_real h,infinite_univ⟩
  exact fun d => n F g (a.produces h dc c g d)

open Collapse RelativeL

theorem excluded {U : Set V} (e : InaccessibleCut M U K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M)
    {H : Set (P K)} (hg : (site h e.height).GroundGeneric H) (c : Coherent R) :
    let N := overReals ((site h e.height).ext H)
    Rich N R → ¬ Recorded N R := by
  intro N r
  obtain ⟨n,dc,g⟩ := over_reals e h hm hc hg
  have count : ((site h e.height).ext H).Countable :=
    ((site h e.height).names_countable hm).image _
  exact r.obstruction n.zf (count.mono n.sub) dc c fun F hf => (g F hf).2.2.2.2.1

end Arrays

end Idempotent_Ultrafilters.Universe
