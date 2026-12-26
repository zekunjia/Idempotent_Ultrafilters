module

public import Idempotent_Ultrafilters.RawPathCode
public import Idempotent_Ultrafilters.RawPath

/-! # Obtaining a ground-coded path at a generic condition

Seriality at members of the filter need not hold in the entire cone.
A dense alternative tests incompatibility with the initial condition,
failure of all possible continuations at an active state, or a full
ground path. The first two alternatives are impossible in the filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {B E R a : V}

def Stuck (B E R q : V) :=
  ∃ x ∈ B, ActiveAt E q x ∧
    ¬∃ r ∈ S.carrier, S.refines r q ∧ ∃ y ∈ B, ActiveAt E r y ∧ EdgeAt R r x y

theorem stuck_def (h : TransitiveZF M) (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M) :
    Definable M (fun v : Env 1 => S.Stuck B E R (v 0)) := by
  unfold Stuck
  apply Tower.bex h (Term.param hb)
  let q := (first M 0).weaken
  let x := first M 1
  apply ((Term.param he).relation q x h).and
  apply Definable.neg
  apply Tower.bex h (Term.param S.inside)
  let r := first M 2
  apply (S.test r q.weaken).and
  apply Tower.bex h (Term.param hb)
  let y := first M 3
  exact ((Term.param he).relation r.weaken y h).and
    ((Term.param hr).relation r.weaken (x.weaken.weaken.pair y h) h)

theorem serial_of_not_stuck {p : P}
    (hs : ∀ q ≤ p, ¬S.Stuck B E R (S.code q)) : S.serial_below B E R p := by
  intro q hq x hx ha
  by_contra hn
  apply hs q hq
  refine ⟨x,hx,ha,?_⟩
  rintro ⟨c,hc,hle,hy⟩
  obtain ⟨r,rfl⟩ := (S.elements c).mp hc
  exact hn ⟨r,(S.law r q).mp hle,hy⟩

def PathAlternative (B E R a p q : V) :=
  (¬∃ r ∈ S.carrier, S.refines r p ∧ S.refines r q) ∨
    S.Stuck B E R q ∨ PathAt M B E R a q

theorem path_alternative_def (h : TransitiveZF M) (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M)
    (ha : a ∈ M) (p : P) :
    Definable M (fun v : Env 1 => S.PathAlternative B E R a (S.code p) (v 0)) := by
  unfold PathAlternative
  refine Definable.or ?_ ((S.stuck_def h hb he hr).or (path_def h hb he hr ha))
  apply Definable.neg
  apply Tower.bex h (Term.param S.inside)
  let r := first M 1
  exact (S.test r (Term.param (S.internal h p))).and (S.test r (first M 0).weaken)

theorem generic_path (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M)
    (hm : ∀ p q : P, q ≤ p → ∀ x ∈ B, ActiveAt E (S.code p) x → ActiveAt E (S.code q) x)
    (hn : ∀ p q : P, q ≤ p → ∀ x ∈ B, ∀ y ∈ B,
      EdgeAt R (S.code p) x y → EdgeAt R (S.code q) x y)
    {G : Set P} (hg : S.GroundGeneric G)
    (hs : ∀ p ∈ G, ∀ x ∈ B, ActiveAt E (S.code p) x →
      ∃ q ∈ G, q ≤ p ∧ ∃ y ∈ B, ActiveAt E (S.code q) y ∧ EdgeAt R (S.code q) x y)
    (ha : a ∈ B) (hp : ∃ p ∈ G, ActiveAt E (S.code p) a) :
    ∃ q ∈ G, PathAt M B E R a (S.code q) := by
  obtain ⟨p,hpg,hpa⟩ := hp
  obtain ⟨t,ht,heq⟩ :=
    (S.path_alternative_def h hb he hr (h.transitive hb ha) p).separate h S.inside
  have eq (q : P) : S.code q ∈ t ↔ S.PathAlternative B E R a (S.code p) (S.code q) :=
    (heq _).trans (and_iff_right (S.point q))
  have hd : Dense {q | S.code q ∈ t} := by
    intro q
    by_cases hcomp : ∃ r ∈ S.carrier, S.refines r (S.code p) ∧ S.refines r (S.code q)
    · obtain ⟨c,hc',hrp,hrq⟩ := hcomp
      obtain ⟨r,rfl⟩ := (S.elements c).mp hc'
      have hrq' := (S.law r q).mp hrq
      by_cases bad : ∃ u ≤ r, S.Stuck B E R (S.code u)
      · obtain ⟨u,hu,hbad⟩ := bad
        exact ⟨u,(eq u).mpr (Or.inr (Or.inl hbad)),hu.trans hrq'⟩
      have hserial : S.serial_below B E R r :=
        S.serial_of_not_stuck fun u hu hu' => bad ⟨u,hu,hu'⟩
      have hra := hm p r ((S.law r p).mp hrp) a ha hpa
      obtain ⟨u,hu,hpath⟩ := S.lower_path h hc hcl hb he hr hm hn hserial ha hra
      exact ⟨u,(eq u).mpr (Or.inr (Or.inr hpath)),hu.trans hrq'⟩
    · exact ⟨q,(eq q).mpr (Or.inl hcomp),le_rfl⟩
  obtain ⟨q,hq,hqt⟩ := hg.2 t ht hd
  refine ⟨q,hq,?_⟩
  rcases (eq q).mp hqt with hi|⟨x,hx,hactive,hstuck⟩|hpath
  · obtain ⟨r,_,hrp,hrq⟩ := hg.1.common hpg hq
    exact (hi ⟨_,S.point r,(S.law r p).mpr hrp,(S.law r q).mpr hrq⟩).elim
  · obtain ⟨r,_,hrq,hsucc⟩ := hs q hq x hx hactive
    exact (hstuck ⟨_,S.point r,(S.law r q).mpr hrq,hsucc⟩).elim
  · exact hpath

end Idempotent_Ultrafilters.Universe.Site
