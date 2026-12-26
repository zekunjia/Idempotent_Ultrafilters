module

public import Idempotent_Ultrafilters.MassTagBridge

/-! # Regularity and reflection for the two signs of a bundled law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit Collapse RelativeL Rel.Profile.Tag
set_option synthInstance.maxSize 512

namespace Bundle

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {F : Words.Family} {r : Set ℕ}
  (b : Bundle e h G F r) (hm : M.Countable) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

include hm hc hg

theorem regular (int : Arrays.Internal (overReals ((site h e.height).ext G)) F) :
    let W := (site h e.height).ext G
    ∀ a, Dyadic.TwoCores W (Dyadic.weave numbers) (b.listing.law numbers)
      (good W b.listing.address F a) (1 / 4) := by
  intro W a
  have hw := (site h e.height).generic_extension h hg
  have n := least_reals hw
  have same : reals (overReals W) = reals W := n.same
  have idx := b.listing.index hw (b.mid.sub hg)
  have lower : MapCode (overReals W) b.listing.address :=
    (graph_iff n.zf).mpr (same.symm ▸ (graph_iff hw).mp idx)
  have class_in := good_mem n.zf lower int a
  have eq : good (overReals W) b.listing.address F a = good W b.listing.address F a := by
    unfold good
    rw [same]
  rw [eq] at class_in
  obtain ⟨J,cj,cp,tr,sgn,d,p⟩ := over_reals_sample_regular e h hm hc hg
    (Dyadic.weave numbers) (b.listing.law numbers) (same.symm ▸ b.coded hg)
    _ class_in (1/4) (by norm_num)
  rw [same] at tr
  exact ⟨J,fun j => (cj j).transfer n.zf hw same,cp,tr,sgn,d,p⟩

theorem reflects
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! a : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) a Y) :
    Reflects ((site h e.height).ext G) b.listing.address F (b.listing.law numbers) := by
  intro L cl pos
  obtain ⟨z,hz,mz,ex,_,a,ha⟩ := b.compact_reads hm hc hg compare cl.1 pos
  exact ⟨z,hz,a,(good_iff a).mpr ⟨mz,ex,ha⟩⟩

end Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
