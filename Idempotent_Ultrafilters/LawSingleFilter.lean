module

public import Idempotent_Ultrafilters.LawSingleProfile
public import Idempotent_Ultrafilters.LawSingleSurvival

/-!
# Genuine coded samples in internal compact tests of positive probability

The lifting from positive mass to a filter is carried out externally.
The factor which reads observations from the filter is coded by ground
tables, so the open requests on the filter reflect into the larger model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words MeasureTheory Filter
open scoped Classical

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}
  (d : System N W v R) {K : Mixed.Family}

def Responses (X : Set ℕ) (H : Set d.stage.P) : Prop :=
  range (d.filterRow H) = reals (d.stage.site.ext H) ∧
  (∃ w, family w ∈ d.stage.site.ext H ∧ Mixed.FreeOn (reals (d.stage.site.ext H)) w ∧
    ∀ a : Member d.B, d.filterRow H a ∈ w ↔ d.stage.Hit H (d.answer a.val)) ∧
  ∀ F : Finset (Member d.B), ∀ b : ℕ, ∃ m ∈ X, b ≤ m ∧
    ∀ a ∈ F, (m ∈ d.filterRow H a ↔ d.stage.Hit H (d.answer a.val))

theorem responses_of_chart {t : SampleNames d.stage.site} (tb : t.labels = d.B)
    (full : t.Complete) (D : Sample.Board t) (H : Set d.stage.P)
    (gen : d.stage.site.GroundGeneric H)
    (eq : ∀ a : Member d.B,
      (SampleNames.Hit d.stage.site H t.yes a.val ↔ d.stage.Hit H (d.answer a.val)) ∧
      t.row H a.val = d.filterRow H a)
    (ret : ∀ n, D.ReturnAt X H n) : d.Responses X H := by
  obtain ⟨cov,w,mw,free,answer⟩ := D.ultrafilter d.model gen full ret
  have entry (a : Member d.B) : a.val ∈ t.labels := tb.symm ▸ a.property
  refine ⟨Set.ext fun A => ?_,⟨w,mw,free,fun a => ?_⟩,fun F b => ?_⟩
  · rw [cov]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,entry a,(eq a).2⟩
    rintro ⟨a,ma,rfl⟩
    let p : Member d.B := ⟨a,tb ▸ ma⟩
    exact ⟨p,(eq p).2.symm⟩
  · rw [← (eq a).2,answer a.val (entry a)]
    exact (eq a).1
  · have sb : ∀ x ∈ F.image Subtype.val, x ∈ t.labels := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      exact entry a
    obtain ⟨m,⟨mx,ok⟩,bm⟩ := (D.infinite_hits ret _ sb).exists_gt b
    refine ⟨m,mx,bm.le,fun a ha => ?_⟩
    rw [← (eq a).2]
    exact (ok _ (Finset.mem_image_of_mem _ ha)).symm.trans (eq a).1

theorem ae_board (hm : N.Countable) (hw : TransitiveZF W)
    (dc : DependentChoice W) (sub : N ⊆ W)
    (sb : SmallSet W d.B) (sc : SmallSet W d.stage.site.carrier)
    (sp : SmallSet W (internalPower N d.stage.site.carrier))
    (c : Word ≃ ℕ) (s : ℕ → Member d.B) (hx : X ∈ v) :
    ∃ t : SampleNames d.stage.site, t.labels = d.B ∧ t.Complete ∧
      ∃ D : Sample.Board t, D.Indexed W ∧
      (∀ H : Set d.stage.P,
        (∀ i, i ∈ t.row H D.maskLabel ↔ d.stage.Hit H (d.seed i)) ∧
        ∀ a : Member d.B,
          (SampleNames.Hit d.stage.site H t.yes a.val ↔ d.stage.Hit H (d.answer a.val)) ∧
          t.row H a.val = d.filterRow H a) ∧
      ∀ᵐ y ∂d.law.toMeasure,
        d.stage.site.GroundGeneric (d.filter y) ∧
        (∀ i, (sample c.toEmbedding s y).1 (c.symm i) = true ↔ i ∈ t.row (d.filter y) D.maskLabel) ∧
        (∀ i, (sample c.toEmbedding s y).2 i = true ↔
          SampleNames.Hit d.stage.site (d.filter y) t.yes (s i).val) ∧
        ∀ n, D.ReturnAt X (d.filter y) n := by
  obtain ⟨t,tb,full,z,mz,chart⟩ := d.charts
  obtain ⟨l,ml,el,all⟩ := sb.listing hw dc (sub d.labels_mem) (tb ▸ mz)
  obtain ⟨D,idx,eq,_,_⟩ := Sample.Board.of_small d.model hw dc sub d.stage.site sc
    (fun _ => mem_internalPower) sp t mz d.model.empty ml (fun i => tb.symm ▸ el i)
      (fun a ma => all _ (tb ▸ ma))
  let u (i : ℕ) : Member d.B := ⟨D.label i,tb ▸ D.entry i⟩
  have good : ∀ᵐ y ∂d.law.toMeasure,
      d.stage.site.GroundGeneric (d.filter y) ∧
      (∀ i, (sample c.toEmbedding s y).1 (c.symm i) = true ↔ i ∈ t.row (d.filter y) D.maskLabel) ∧
      (∀ i, (sample c.toEmbedding s y).2 i = true ↔
        SampleNames.Hit d.stage.site (d.filter y) t.yes (s i).val) ∧
      ∀ n, D.ReturnAt X (d.filter y) n := by
    filter_upwards [d.generic hm,d.chart_hits hm,ae_all_iff.mpr (d.return_prefix u hx)]
      with y gen obs ret
    obtain ⟨seed,read⟩ := chart (d.filter y)
    have hit (a : Member d.B) := (obs.2 a).1.trans (read a).1.symm
    refine ⟨gen,fun i => ?_,fun i => hit (s i),fun n => ?_⟩
    · rw [eq,seed,← obs.1]
      change y (.inl (c (c.symm i))) = true ↔ _
      rw [Equiv.apply_symm_apply]
      rfl
    obtain ⟨m,mx,le,r⟩ := ret n
    refine ⟨m,mx,le,fun i hi => ?_⟩
    have re := (obs.2 (u i)).2.trans (read (u i)).2.symm
    exact ((hit (u i)).symm.trans (iff_of_eq (congrArg (· = true) (r i hi).symm))).trans
      (Set.ext_iff.mp re m)
  exact ⟨t,tb,full,D,idx,by rw [eq]; exact chart,good⟩

theorem sample_filter_of_small (hm : N.Countable) (hw : TransitiveZF W)
    (dc : DependentChoice W) (sub : N ⊆ W)
    (sb : SmallSet W d.B) (sc : SmallSet W d.stage.site.carrier)
    (sp : SmallSet W (internalPower N d.stage.site.carrier))
    (c : Word ≃ ℕ) (s : ℕ → Member d.B) (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (hx : X ∈ v) (mx : X ∈ reals W) (mk : family K ∈ W)
    (pos : (d.law.toMeasure.map (sample c.toEmbedding s)) (Dyadic.samples (Dyadic.weave c) K) ≠ 0) :
    ∃ H, d.stage.site.GroundGeneric H ∧ d.stage.site.labels H ∈ W ∧
      ∃ z ∈ Dyadic.samples (Dyadic.weave c) K, Dyadic.sampleCode (Dyadic.weave c) z ∈ reals W ∧
        (∀ i, z.1 (c.symm i) = true ↔ d.stage.Hit H (d.seed i)) ∧
        (∀ i, z.2 i = true ↔ d.stage.Hit H (d.answer (s i).val)) ∧ d.Responses X H := by
  obtain ⟨t,tb,full,D,idx,chart,good⟩ := d.ae_board hm hw dc sub sb sc sp c s hx
  rw [Measure.map_apply (sample_measurable _ _) (Dyadic.samples_compact _ _).measurableSet] at pos
  by_contra no
  apply pos
  apply measure_mono_null _ (ae_iff.mp good)
  intro y hy witness
  obtain ⟨gen,seed,ans,ret⟩ := witness
  have es (i) : (s i).val ∈ t.labels := tb.symm ▸ (s i).property
  obtain ⟨H,gh,mh,r,z',cz,mz',a,b⟩ := idx.compact_return d.model hw dc sub ms es mk mx
    gen hy seed ans ret
  exact no ⟨H,gh,mh,z',cz,mz',fun i => (a i).trans ((chart H).1 i),
    fun i => (b i).trans ((chart H).2 (s i)).1,d.responses_of_chart tb full D H gh (chart H).2 r⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
