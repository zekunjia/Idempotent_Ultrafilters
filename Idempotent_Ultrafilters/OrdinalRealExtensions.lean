module

public import Idempotent_Ultrafilters.OrdinalRealLift
public import Idempotent_Ultrafilters.OrdinalRealSequence
public import Idempotent_Ultrafilters.FirstUncountableTransfer

/-! # Uniform class maps for successive generic extensions

The first extension uses the ultrafilter as its only graph parameter.
The second uses just this ultrafilter and the coded sequence filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {M N W S : Set V}

theorem ClassMap.covers_ground (h : TransitiveZF M) (eq : N = overReals M)
    {f : ClassMap N ∅} (surj : f.Onto (family (reals N))) (S : Set V) :
    ∃ g : ClassMap M S, g.Covers N (family (reals M)) := by
  have low : LeastRealModel M N := eq.symm ▸ least_reals h
  obtain ⟨g,ok⟩ := f.lift h eq S
  refine ⟨g,fun x mx => ?_⟩
  obtain ⟨a,ma,oa,t,mt,d⟩ := surj x mx
  exact ⟨a,low.sub ma,oa,t,by rwa [← low.same],
    (ok a ma t (low.zf.transitive (reals_mem low.zf) mt)).trans d⟩

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

theorem over_reals_class_maps (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := overReals W
    let n := least_reals (models e h hc hg).outer
    (∃ f : ClassMap N ∅, f.Onto (family (reals N))) ∧
    ∀ F : Set (Reservoir N), ∀ hf : Generic F,
      let A := (reservoirSite n.zf).ext F
      let u := family (genericFamily F)
      N = overReals A ∧ (∃ g : ClassMap A {u}, g.Onto (family (reals A))) ∧
      ∀ H, (SequenceSite.realSite (first_zf n hf)).GroundGeneric H →
        let Z := SequenceSite.realSite (first_zf n hf)
        let T := Z.ext H
        N = overReals T ∧ SequenceSite.indices H = K ∧
        ∃ r : ClassMap T {u,Z.labels H}, r.Onto K := by
  intro W N n
  obtain ⟨_,_,o⟩ := over_reals_first e h hm hc hg
  obtain ⟨_,_,p⟩ := over_reals e h hm hc hg
  obtain ⟨f,surj⟩ := n.class_map
  refine ⟨⟨f,surj⟩,?_⟩
  intro F hf A u
  let R := reservoirSite n.zf
  obtain ⟨_,ad,_,_,_,_,second⟩ := p F hf
  have na : N = overReals A :=
    overReals_eq (n.same.symm.trans ad.same) fun i oi =>
      (n.ord i oi).symm.trans (R.ordinals n.zf hf.1 i oi).symm
  have first (B : Set V) (hb : TransitiveZF B) (sub : A ⊆ B) (nb : N = overReals B)
      (S : Set V) (us : u ∈ S) :
      ∃ g : ClassMap B S, g.Covers A (family (reals B)) := by
    obtain ⟨base,d⟩ := ClassMap.covers_ground hb nb surj S
    have labels : R.labels F ∈ B ∩ S := by
      rw [show R.labels F = u from reservoir_labels n.zf F]
      exact ⟨sub ad.added,us⟩
    exact d.names hb R labels
  refine ⟨na,first A ad.zf Set.Subset.rfl na {u} (by simp),?_⟩
  intro H hh Z T
  have pair := (second H hh).2.1
  have bw : RealModel T A :=
    ⟨pair.lower,pair.includes,pair.reals_eq,fun i oi => (Z.ordinals ad.zf hh.1 i oi).symm⟩
  have nt := na.trans (overReals_eq bw.same bw.ord)
  have uncount := (o F hf).2 H hh
  obtain ⟨g,b⟩ := first T pair.upper bw.sub nt {u,Z.labels H} (by simp)
  obtain ⟨j,t⟩ := b.names pair.upper Z ⟨Z.generic_mem ad.zf hh.1,by simp⟩
  exact ⟨nt,SequenceSite.indices_eq ad.zf hh bw.same uncount,
    SequenceSite.ordinal_argument ad.zf hh bw.same uncount (by simp [Z]) (f := j) t⟩

end Collapse

end Idempotent_Ultrafilters.Universe
