module

public import Idempotent_Ultrafilters.MassLedgerSpaceMeaning
public import Idempotent_Ultrafilters.SampleGeneric
public import Idempotent_Ultrafilters.SampleMenuOptions
public import Idempotent_Ultrafilters.MassSiteCCC

/-! # Almost sure genericity on the joint event space -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Realization

variable {d : Model N} {z : Realization d} {s t : V} {A C : Set d.Sample}

theorem Meaning.inter (u : z.Meaning s A) (v : z.Meaning t C) :
    z.Meaning (Mass.meet s t) (A ∩ C) := by
  refine (z.meaning_of_read (u.event.meet v.event)
    ((z.clopen_eval s).inter (z.clopen_eval t)) ?_).congr ?_
  · intro i x _
    simp only [Set.mem_inter_iff,mem_ofPred_eq,z.eval_bits u.event,z.eval_bits v.event,
      readAt_meet,ZFSet.mem_inter]
  · filter_upwards [u.2,v.2] with y e f
    exact and_congr e.symm f.symm

variable (z)

def observation (p : d.stage.P) : Set d.Sample :=
  {y | z.eval (d.stage.site.code p) y = true}

theorem observed (p : d.stage.P) : z.Meaning (d.stage.site.code p) (z.observation p) :=
  z.meaning ⟨(d.stage.unpack p).mem,(d.stage.unpack p).stream⟩

theorem full_cover (hm : N.Countable) {p : ℕ → d.stage.P}
    (hp : omegaGraph (fun i => d.stage.site.code (p i)) ∈ N)
    (den : ∀ q, ∃ i, Site.Together q (p i)) :
    z.law.toMeasure (⋃ i, z.observation (p i)) = 1 := by
  obtain ⟨u,m,b⟩ := Meaning.iUnion (z := z) (P := fun i => z.observation (p i)) hp
    (fun i => by rw [readAt_graph]; exact (z.observed (p i)))
  simp only [readAt_graph] at b
  have top : Below d.w (constant d.stage.X) u := by
    apply (d.stage.below_iff_hits hm z.meaning_all.event m.event).mpr
    intro G hg _
    obtain ⟨i,hi⟩ := d.stage.site.hit_options d.model hg hp den
    exact ((d.stage.hit_code hg (p i)).mpr hi).mono (z.observed (p i)).event m.event (b i)
  exact (mem_ae_iff_prob_eq_one₀ m.nullMeasurable).mp
    ((z.meaning_all.below m top).mono fun _ h => h (mem_univ _))

theorem fullWeights (hm : N.Countable) :
    d.stage.site.FullWeights z.law.toMeasure z.observation := by
  refine ⟨fun p => (z.observed p).nullMeasurable,
    fun p q e => (z.observed p).below (z.observed q) e,?_,?_⟩
  · intro p q e
    apply (measureReal_eq_zero_iff (measure_ne_top z.law.toMeasure _)).mp
    rw [((z.observed p).inter (z.observed q)).volume_eq]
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
    rw [← z.full_cover hm hp den]
    exact (measure_mono (iUnion_subset fun i =>
      subset_iUnion (fun x : U => z.observation x.val) (a i))).trans (measure_iUnion_le _)

def filter (y : d.Sample) := {p : d.stage.P | z.eval (d.stage.site.code p) y = true}

theorem generic (hm : N.Countable) :
    ∀ᵐ y ∂z.law.toMeasure, d.stage.site.GroundGeneric (z.filter y) :=
  (z.fullWeights hm).generic d.model d.choice hm

variable {z}

theorem Meaning.hits (m : z.Meaning s A) (hm : N.Countable) :
    ∀ᵐ y ∂z.law.toMeasure, y ∈ A ↔ d.stage.Hit (z.filter y) s := by
  by_cases pos : 0 < volume d.w s
  · obtain ⟨p,rfl⟩ := d.stage.of_stream m.event.1 m.event.2 pos
    filter_upwards [m.unique (z.observed p),z.generic hm] with y hy hg
    exact hy.trans (d.stage.hit_code hg p).symm
  have nul : z.law.toMeasure A = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top z.law.toMeasure _),m.volume_eq]
    exact le_antisymm (not_lt.mp pos) (m.event.2.bounds d.model d.stage.alg d.charge).1
  have miss : ∀ᵐ y ∂z.law.toMeasure, y ∉ A := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using nul
  filter_upwards [miss] with y hy
  exact iff_of_false hy (fun t => pos (t.pos m.event))

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
