module

public import Idempotent_Ultrafilters.TowerCofinal
public import Idempotent_Ultrafilters.TowerThin
public import Idempotent_Ultrafilters.FilterCoding

/-! # A definable tower step

The reservoir first encodes the stage data and then thins to decide the
listed real and select for its graph. The step is absolute for successful
decodings; a separate default makes the recursion total even on invalid codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

noncomputable section

variable {M N : Set V} {X z r : Set ℕ} {y w : V} {k : ℕ}

def act (X z r : Set ℕ) := thin (FilterCoding.Y X z) r

theorem act_term (h : TransitiveZF M) {a b t : Env k → Set ℕ}
    (ha : RealTerm M a) (hb : RealTerm M b) (ht : RealTerm M t) :
    RealTerm M fun v => act (a v) (b v) (t v) :=
  thin_term h (FilterCoding.Y_term h ha hb) ht

theorem act_mem (h : TransitiveZF M) (hx : X ∈ reals M) (hz : z ∈ reals M)
    (hr : r ∈ reals M) : act X z r ∈ reals M :=
  thin_mem h (FilterCoding.Y_mem h hx hz) hr

theorem act_subset (X z r : Set ℕ) : act X z r ⊆ X :=
  (thin_subset _ _).trans (FilterCoding.Y_subset _ _)

theorem act_infinite (hx : X.Infinite) (z r : Set ℕ) : (act X z r).Infinite :=
  thin_infinite (FilterCoding.Y_infinite hx z) r

def Step (M : Set V) (X z : Set ℕ) (y : V) : Prop :=
  ∃ c ∈ M, ∃ g ∈ M, ∃ r ∈ reals M, Payload M z c g r ∧ y = state c g r (act X z r)

theorem step_def (h : TransitiveZF M) {a b : Env k → Set ℕ} {t : Env k → V}
    (ha : RealTerm M a) (hb : RealTerm M b) (ht : Term M t) :
    Definable M fun v => Step M (a v) (b v) (t v) := by
  unfold Step
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply exReal h
  have c := (first M k).weaken.weaken
  have g := (first M (k+1)).weaken
  have u := (first M (k+2)).toReal h
  have x := ha.weaken.weaken.weaken
  have z := hb.weaken.weaken.weaken
  exact (payload_def h z c g u).and (ht.weaken.weaken.weaken.eq
    (c.pair (g.pair (u.pair (act_term h x z u) h) h) h))

theorem Step.unique (e : Step M X z y) (d : Step N X z w) : y = w := by
  obtain ⟨c,_,g,_,r,_,a,rfl⟩ := e
  obtain ⟨c',_,g',_,r',_,b,rfl⟩ := d
  obtain ⟨rfl,rfl,rfl⟩ := a.unique b
  rfl

theorem Step.mem (e : Step M X z y) (h : TransitiveZF M) (hx : X ∈ reals M) :
    y ∈ M := by
  obtain ⟨c,mc,g,mg,r,mr,a,rfl⟩ := e
  exact ordered_mem h mc (ordered_mem h mg (ordered_mem h mr (act_mem h hx a.mz mr)))

theorem Payload.step {c g : V} (a : Payload M z c g r) (X : Set ℕ) :
    Step M X z (state c g r (act X z r)) :=
  ⟨c,a.mc,g,a.mg,r,a.mr,a,rfl⟩

def DefaultStep (M : Set V) (X z : Set ℕ) (y : V) : Prop :=
  Step M X z y ∨ (¬ ∃ w ∈ M, Step M X z w) ∧ y = ∅

theorem defaultStep_def (h : TransitiveZF M) {a b : Env k → Set ℕ} {t : Env k → V}
    (ha : RealTerm M a) (hb : RealTerm M b) (ht : Term M t) :
    Definable M fun v => DefaultStep M (a v) (b v) (t v) := by
  unfold DefaultStep
  apply (step_def h ha hb ht).or
  apply Definable.and _ (ht.eq (Term.param h.empty))
  apply Definable.neg
  apply Hierarchy.exValue
  exact step_def h ha.weaken hb.weaken (first M k)

theorem Step.total (h : TransitiveZF M) (X z : Set ℕ) :
    ∃! y, y ∈ M ∧ DefaultStep M X z y := by
  by_cases e : ∃ y ∈ M, Step M X z y
  · obtain ⟨y,my,sy⟩ := e
    refine ⟨y,⟨my,Or.inl sy⟩,?_⟩
    rintro w ⟨_,sw|⟨hn,_⟩⟩
    · exact sw.unique sy
    · exact (hn ⟨y,my,sy⟩).elim
  · refine ⟨∅,⟨h.empty,Or.inr ⟨e,rfl⟩⟩,?_⟩
    rintro w ⟨mw,sw|⟨_,eq⟩⟩
    · exact (e ⟨w,mw,sw⟩).elim
    · exact eq

theorem DefaultStep.eq_of_step (d : DefaultStep M X z y) (h : TransitiveZF M)
    (hx : X ∈ reals M) (s : Step M X z w) : y = w :=
  d.elim (fun e => e.unique s) fun e => (e.1 ⟨w,s.mem h hx,s⟩).elim

end

end Idempotent_Ultrafilters.Universe.Tower
