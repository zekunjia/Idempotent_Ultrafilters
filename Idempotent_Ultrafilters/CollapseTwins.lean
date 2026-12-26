module

public import Idempotent_Ultrafilters.CollapseTwinBound
public import Idempotent_Ultrafilters.CollapseCriterion

/-! # Separation from ground paired sites -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Sample

def PairedSite (D W N : Set V) (w : Mixed.Family) : Prop :=
  ∃ I : Type, ∃ _ : Preorder I, Nonempty I ∧ ∃ S : Site N I,
    (∃ C ∈ D, S.carrier ⊆ C) ∧
    (∀ A, S.MaximalFamily A → SmallSet N (S.labels A)) ∧
    ∃ t : SampleNames S, t.Complete ∧ SmallSet W t.labels ∧
      ∃ z ∈ t.labels, Card.Twins t z w

/-- If the inner model has an endpoint ideal, a countable intermediate
model with a selective ultrafilter fails the paired-site condition. -/
theorem paired_obstruction (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal (realInner ((site h e.height).ext G)) J) :
    let W := (site h e.height).ext G
    ∃ N, Intermediate e h G N ∧ N.Countable ∧ InternalChoice N ∧
      SmallSet W (family (reals N)) ∧ ∃ w, family w ∈ N ∧ SelectiveOn N w ∧
      ¬ PairedSite D W N w := by
  intro W
  have mo := models e h hc hg
  obtain ⟨a,ha,x,mx,φ,he⟩ := late_definition e h hc hg hj
  obtain ⟨N,w,R,mr,m,_,cn,ad,_,pr,r⟩ :=
    reflecting_intermediate e h hm hc hg ha univ
      (univ_real (stage_zf e h hg ha)) infinite_univ
  have sr := stage_countable e h hc hg ha
  rw [ad.same] at sr
  refine ⟨N,m,m.countable hm,cn,sr,w,ad.added,ad.selective,?_⟩
  rintro ⟨I,ord,ne,S,⟨C,mc,small⟩,ccc,t,complete,st,z,mz,tw⟩
  exact m.twin_bound hm hc hg cn (hj.enlarge (realInner.subset W) mo.reals_eq)
    (ad.includes mx) φ he r mr pr.1 mc small ccc t complete st mz tw

theorem no_ideal_of_paired_sites (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := realInner W
    (∀ B, Intermediate e h G B → B.Countable → InternalChoice B →
      SmallSet W (family (reals B)) → ∀ w, family w ∈ B → SelectiveOn B w →
        PairedSite D W B w) →
      ¬ ∃ J, EndpointIdeal N J := by
  intro W N supply
  rintro ⟨J,hj⟩
  obtain ⟨B,m,count,cb,sr,w,mw,sw,no⟩ := paired_obstruction e h hm hc hg hj
  exact no (supply B m count cb sr w mw sw)

theorem separation_of_paired_sites (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := realInner W
    (∀ B, Intermediate e h G B → B.Countable → InternalChoice B →
      SmallSet W (family (reals B)) → ∀ w, family w ∈ B → SelectiveOn B w →
        PairedSite D W B w) →
      ∃ F : Set (Reservoir N), Generic F ∧
        let A := (reservoirSite (models e h hc hg).lower).ext F
        A.Countable ∧ Adjoins N A (genericFamily F) ∧
          ∃ B : Set V, B.Countable ∧ SeparationPair A B (genericFamily F) := by
  intro W N supply
  exact separation_of_no_ideal e h hm hc hg (no_ideal_of_paired_sites e h hm hc hg supply)

end Idempotent_Ultrafilters.Universe.Collapse
