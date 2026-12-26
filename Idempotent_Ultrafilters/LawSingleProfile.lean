module

public import Idempotent_Ultrafilters.LawSingleAgreement
public import Idempotent_Ultrafilters.MassRowAtoms
public import Idempotent_Ultrafilters.MassAtlasRows

/-! # Reading a free ultrafilter in the generic extension of one sheet -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}

variable (d : System N W v R)

/-- A full reading includes every label, regardless of the smaller
collection used to report the observations. -/
def data (y : Sheet d.B) (a : Member d.B) : Set ℕ := {m | y (.inr (a,some m)) = true}

def affirmative (y : Sheet d.B) : Mixed.Family :=
  {A | ∃ a : Member d.B, d.data y a = A ∧ y (.inr (a,none)) = true}

def digits (y : Sheet d.B) : Set ℕ := {i | y (.inl i) = true}

structure Profile (y : Sheet d.B) : Prop where
  gen : d.stage.site.GroundGeneric (d.filter y)
  seed : d.digits y ∈ reals (d.stage.site.ext (d.filter y))
  cover : range (d.data y) = reals (d.stage.site.ext (d.filter y))
  internal : family (d.affirmative y) ∈ d.stage.site.ext (d.filter y)
  free : Mixed.FreeOn (reals (d.stage.site.ext (d.filter y))) (d.affirmative y)
  answer : ∀ a, d.data y a ∈ d.affirmative y ↔ y (.inr (a,none)) = true

def filterRow (H : Set d.stage.P) (a : Member d.B) :=
  {m | d.stage.Hit H (row N (coords N d.H) a.val m)}

/-- A single complete table for the events read from an arbitrary filter. -/
theorem charts :
    ∃ t : SampleNames d.stage.site, t.labels = d.B ∧ t.Complete ∧
      ∃ z ∈ t.labels, ∀ H : Set d.stage.P,
        (∀ i, i ∈ t.row H z ↔ d.stage.Hit H (d.seed i)) ∧
        ∀ a : Member d.B,
          (SampleNames.Hit d.stage.site H t.yes a.val ↔ d.stage.Hit H (d.answer a.val)) ∧
          t.row H a.val = d.filterRow H a := by
  obtain ⟨L,lb,lr,ly,z,mz,rz⟩ := realize_atlas d.model d.choice d.universe_mem d.hered
    d.labels_mem d.sub d.charge d.valid d.full
  obtain ⟨t,tl,eq⟩ := L.code
  have tb := tl.trans lb
  refine ⟨t,tb,?_,z,tb.symm ▸ mz,?_⟩
  · intro T mt _
    obtain ⟨a,ma,e⟩ := L.covers d.choice mt
    exact ⟨a,tl.symm ▸ ma,fun H hg i => ((eq H a ma).2 i).trans (e H hg i)⟩
  intro H
  constructor
  · intro i
    rw [(eq H z (lb.symm ▸ mz)).2,rz]
    rfl
  intro a
  obtain ⟨e,f⟩ := eq H a.val (lb.symm ▸ a.property)
  rw [ly] at e
  rw [lr] at f
  exact ⟨e,Set.ext f⟩

/-- The ground tables read the observations almost surely. -/
theorem chart_hits (hm : N.Countable) :
    ∀ᵐ y ∂d.law.toMeasure,
      (∀ i, i ∈ d.digits y ↔ d.stage.Hit (d.filter y) (d.seed i)) ∧
      ∀ a : Member d.B,
        (y (.inr (a,none)) = true ↔ d.stage.Hit (d.filter y) (d.answer a.val)) ∧
        d.data y a = d.filterRow (d.filter y) a := by
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  have aeh := ae_all_iff.mpr (fun a => (d.answer_visible a).meaning.hits hm)
  have aer := ae_all_iff.mpr (fun a => ae_all_iff.mpr
    (fun i => (Visible.row d a i).meaning.hits hm))
  have aez := ae_all_iff.mpr (fun i => (d.seed_visible i).meaning.hits hm)
  filter_upwards [aeh,aer,aez] with y hy hr hz
  exact ⟨hz,fun a => ⟨hy a,Set.ext (hr a)⟩⟩

/-- A single complete table for all the observations, and a single
internal index for the seed digits. -/
theorem reading (hm : N.Countable) :
    ∃ t : SampleNames d.stage.site, t.labels = d.B ∧ t.Complete ∧
      ∃ z ∈ t.labels, ∀ᵐ y ∂d.law.toMeasure,
        t.row (d.filter y) z = d.digits y ∧ ∀ a : Member d.B,
          (y (.inr (a,none)) = true ↔
            SampleNames.Hit d.stage.site (d.filter y) t.yes a.val) ∧
          d.data y a = t.row (d.filter y) a.val := by
  obtain ⟨t,tb,tc,z,mz,r⟩ := d.charts
  refine ⟨t,tb,tc,z,mz,?_⟩
  filter_upwards [d.chart_hits hm] with y hy
  obtain ⟨seed,eq⟩ := r (d.filter y)
  refine ⟨Set.ext fun i => (seed i).trans (hy.1 i).symm,?_⟩
  intro a
  exact ⟨(hy.2 a).1.trans (eq a).1.symm,(hy.2 a).2.trans (eq a).2.symm⟩

theorem profile (hm : N.Countable) (hx : X ∈ v) :
    ∀ᵐ y ∂d.law.toMeasure, d.Profile y ∧ ∃ Y ⊆ X, d.Agrees y Y := by
  obtain ⟨t,tb,full,z,mz,good⟩ := d.reading hm
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  let : Nonempty (Member d.B) := ⟨⟨z,tb ▸ mz⟩⟩
  obtain ⟨s,onto⟩ := exists_surjective_nat (Member d.B)
  filter_upwards [d.generic hm,good,d.agreement hm hx] with y gen hit realizer
  refine ⟨?_,realizer⟩
  obtain ⟨Y,_,inf,ag⟩ := realizer
  let F : Law.Tests := fun i _ m => y (.inr (s i,some m))
  let p : Law.Sample := (fun _ => false,fun i => y (.inr (s i,none)))
  have read : t.Reads (d.filter y) F p := by
    refine ⟨fun i => (s i).val,fun i => tb.symm ▸ (s i).property,?_,
      fun i => (hit.2 (s i)).1,fun i m => Set.ext_iff.mp (hit.2 (s i)).2 m⟩
    intro a ma
    obtain ⟨i,e⟩ := onto ⟨a,tb ▸ ma⟩
    exact ⟨i,congrArg Subtype.val e⟩
  have hy : Law.Realizes F p Y := ⟨inf,fun i => ag (s i)⟩
  have er : Law.testSet F p = d.data y ∘ s := rfl
  have ef : answerFamily F p = d.affirmative y := by
    ext A
    constructor
    · rintro ⟨i,rfl,e⟩
      exact ⟨s i,rfl,e⟩
    rintro ⟨a,rfl,e⟩
    obtain ⟨i,rfl⟩ := onto a
    exact ⟨i,rfl,e⟩
  have cov := t.coverage d.model gen read full
  obtain ⟨inside,free,_⟩ := t.realized d.model gen read full hy
  rw [ef] at inside free
  rw [er,range_comp,onto.range_eq,image_univ] at cov
  refine ⟨gen,hit.1 ▸ t.row_mem d.model gen mz,cov,inside,free,fun a => ?_⟩
  obtain ⟨i,rfl⟩ := onto a
  rw [← ef]
  exact answerFamily.answer hy i

theorem pseudo {y : Sheet d.B} {Y : Set ℕ} (a : d.Agrees y Y) :
    Pseudo (d.affirmative y) Y := by
  refine ⟨a.1,?_⟩
  rintro _ ⟨u,rfl,e⟩
  obtain ⟨b,hb⟩ := a.2 u
  exact (finite_Iio b).subset fun m hm =>
    lt_of_not_ge fun le => hm.2 ((hb m hm.1 le).trans e)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
