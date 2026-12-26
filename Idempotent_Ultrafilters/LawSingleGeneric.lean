module

public import Idempotent_Ultrafilters.MassRowCountable
public import Idempotent_Ultrafilters.SampleGeneric
public import Idempotent_Ultrafilters.SampleMenuOptions
public import Idempotent_Ultrafilters.MassSiteCCC

/-! # Genericity of the readings of one sheet

All order and compatibility relations are imposed only up to null sets.
To check fullness, list an internal maximal antichain, realize its countable
join on the sheet, and reflect its being a cover using generic filters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open Set ForcingName MeasureTheory Filter
open scoped Classical

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
variable {d : System N W v R} {s t : V} {A C : Set (Sheet d.B)}

theorem Visible.inter (u : d.Visible s A) (z : d.Visible t C) :
    d.Visible (Mass.meet s t) (A ∩ C) := by
  refine ⟨u.event.meet z.event,u.clopen.inter z.clopen,?_⟩
  intro i x hx
  rw [readAt_meet,ZFSet.mem_inter,Set.mem_inter_iff,u.readout i x hx,z.readout i x hx]

variable (d)

noncomputable def observation (p : d.stage.P) : Set (Sheet d.B) :=
  (d.visible (s := d.stage.site.code p) ⟨(d.stage.unpack p).mem,(d.stage.unpack p).stream⟩).choose

theorem observed (p : d.stage.P) : d.Visible (d.stage.site.code p) (d.observation p) :=
  (d.visible (s := d.stage.site.code p) ⟨(d.stage.unpack p).mem,(d.stage.unpack p).stream⟩).choose_spec

theorem full_cover (hm : N.Countable) {p : ℕ → d.stage.P}
    (hp : omegaGraph (fun i => d.stage.site.code (p i)) ∈ N)
    (den : ∀ q, ∃ i, Site.Together q (p i)) :
    d.law.toMeasure (⋃ i, d.observation (p i)) = 1 := by
  obtain ⟨u,m,b⟩ := Meaning.iUnion (d := d) (P := fun i => d.observation (p i)) hp
    (fun i => by rw [readAt_graph]; exact (d.observed (p i)).meaning)
  simp only [readAt_graph] at b
  have top : Below d.w (constant d.stage.X) u := by
    apply (d.stage.below_iff_hits hm d.visible_all.event m.event).mpr
    intro G hg _
    obtain ⟨i,hi⟩ := d.stage.site.hit_options d.model hg hp den
    exact ((d.stage.hit_code hg (p i)).mpr hi).mono (d.observed (p i)).event m.event (b i)
  exact (mem_ae_iff_prob_eq_one₀ m.nullMeasurable).mp
    ((d.visible_all.meaning.below m top).mono fun _ h => h (mem_univ _))

theorem fullWeights (hm : N.Countable) :
    d.stage.site.FullWeights d.law.toMeasure d.observation := by
  refine ⟨fun p => (d.observed p).meaning.nullMeasurable,
    fun p q e => (d.observed p).meaning.below (d.observed q).meaning e,?_,?_⟩
  · intro p q e
    apply (measureReal_eq_zero_iff (measure_ne_top d.law.toMeasure _)).mp
    rw [((d.observed p).inter (d.observed q)).volume_eq]
    exact d.stage.volume_disjoint e
  · intro U hu
    let S := d.stage.site
    obtain ⟨p,ep,_⟩ := hu.cover (Classical.arbitrary d.stage.P)
    obtain ⟨f,hf,ef,onto⟩ := (d.stage.ccc d.choice U hu).listing d.model
      (d.choice.dependentChoice d.model) (S.labels_of_coded d.model hu.coded)
      (S.code_mem_labels ep)
    choose a ea using fun i => ZFSet.mem_range.mp (ef i)
    have hp : omegaGraph (fun i => S.code (a i).val) ∈ N := by
      rwa [show (fun i => S.code (a i).val) = f from funext ea]
    have den (q : d.stage.P) : ∃ i, Site.Together q (a i).val := by
      obtain ⟨z,hz,h⟩ := hu.cover q
      obtain ⟨i,e⟩ := onto _ (S.code_mem_labels hz)
      exact ⟨i,(S.inj ((ea i).trans e)).symm ▸ h⟩
    let : Countable d.stage.P := S.countable d.model hm
    rw [← d.full_cover hm hp den]
    exact (measure_mono (iUnion_subset fun i =>
      subset_iUnion (fun x : U => d.observation x.val) (a i))).trans (measure_iUnion_le _)

def filter (y : Sheet d.B) := {p : d.stage.P | y ∈ d.observation p}

theorem generic (hm : N.Countable) :
    ∀ᵐ y ∂d.law.toMeasure, d.stage.site.GroundGeneric (d.filter y) :=
  (d.fullWeights hm).generic d.model d.choice hm

variable {d}

theorem Meaning.hits (m : d.Meaning s A) (hm : N.Countable) :
    ∀ᵐ y ∂d.law.toMeasure, y ∈ A ↔ d.stage.Hit (d.filter y) s := by
  by_cases pos : 0 < volume d.w s
  · obtain ⟨p,rfl⟩ := d.stage.of_stream m.event.1 m.event.2 pos
    filter_upwards [m.unique (d.observed p).meaning,d.generic hm] with y hy hg
    exact hy.trans (d.stage.hit_code hg p).symm
  have nul : d.law.toMeasure A = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top d.law.toMeasure _),m.volume_eq]
    exact le_antisymm (not_lt.mp pos) (m.event.2.bounds d.model d.stage.alg d.charge).1
  have miss : ∀ᵐ y ∂d.law.toMeasure, y ∉ A := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using nul
  filter_upwards [miss] with y hy
  exact iff_of_false hy (fun t => pos (t.pos m.event))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
