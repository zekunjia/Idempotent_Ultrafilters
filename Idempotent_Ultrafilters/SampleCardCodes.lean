module

public import Idempotent_Ultrafilters.SampleCard
public import Idempotent_Ultrafilters.SampleFacts
public import Idempotent_Ultrafilters.UniverseWellOrder

/-! # Settling coded events by refinement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] (S : Site B I)

/-- A decision on the carrier either witnesses a hit or rules out every
refinement witnessing one. -/
def Settled (T x : V) : Prop :=
  x ∈ S.down T ∨ ∀ y ∈ S.carrier, S.refines y x → y ∉ S.down T

theorem settled_iff (T : V) (p : I) :
    S.Settled T (S.code p) ↔ ∃ b, S.Says T p b := by
  constructor
  · rintro (e | e)
    · exact ⟨true,e⟩
    · exact ⟨false,fun q qp => e _ (S.point q) ((S.law q p).mpr qp)⟩
  · rintro ⟨_|_,e⟩
    · right
      intro y hy yr
      obtain ⟨q,rfl⟩ := (S.elements y).mp hy
      exact e q ((S.law q p).mp yr)
    · exact Or.inl e

theorem settled_dense (T : V) : Dense {p : I | S.Settled T (S.code p)} := by
  intro p
  by_cases e : ∃ q ≤ p, S.code q ∈ S.down T
  · obtain ⟨q,qp,hq⟩ := e
    exact ⟨q,Or.inl hq,qp⟩
  · exact ⟨p,(S.settled_iff T p).mpr ⟨false,fun q qp t => e ⟨q,qp,t⟩⟩,le_rfl⟩

theorem settled_mono {T : V} {p q : I} (qp : q ≤ p) (e : S.Settled T (S.code p)) :
    S.Settled T (S.code q) := by
  obtain ⟨b,hb⟩ := (S.settled_iff T p).mp e
  exact (S.settled_iff T q).mpr ⟨b,S.says_mono qp hb⟩

variable {k : ℕ} {t a x : Env k → V}

theorem region_term (h : TransitiveZF B) (ht : Term B t) (ha : Term B a) :
    Term B (fun v => S.region (t v) (a v)) := by
  refine ⟨fun v hv => S.region_mem h (ht.closed v hv) (ha.closed v hv),?_⟩
  exact (WellOrdering.restrictTerm h S.inside (fun v y => ZFSet.pair y (a v) ∈ t v)
    (ht.weaken.relation (first B k) ha.weaken h)).graph

theorem down_term (h : TransitiveZF B) (ht : Term B t) :
    Term B (fun v => S.down (t v)) := by
  refine ⟨fun v hv => S.down_mem h (ht.closed v hv),?_⟩
  have d : Definable B (fun v : Env (k+1) =>
      ∃ y ∈ S.carrier, S.refines (v 0) y ∧ y ∈ t (drop v)) := by
    apply Tower.bex h (Term.param S.inside)
    exact (S.test (first B k).weaken (first B (k+1))).and ((first B (k+1)).mem ht.weaken.weaken)
  exact (WellOrdering.restrictTerm h S.inside
    (fun v z => ∃ y ∈ S.carrier, S.refines z y ∧ y ∈ t v) d).graph

theorem settled_def (h : TransitiveZF B) (ht : Term B t) (hx : Term B x) :
    Definable B (fun v => S.Settled (t v) (x v)) := by
  have d := S.down_term h ht
  apply (hx.mem d).or
  apply Tower.ball h (Term.param S.inside)
  exact (S.test (first B k) hx.weaken).imp ((first B k).mem d.weaken).neg

end Idempotent_Ultrafilters.Universe.Site
