module

public import Idempotent_Ultrafilters.LawSingleCompact

/-! # Recovering a complete sample certificate from a reflected filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {d : System N W v R} {G : Set d.stage.P} {s : ℕ → Member d.B}
  {z : Law.Sample} {T : Law.Tests}

theorem Complete.filter_range (f : d.Complete s) (G : Set d.stage.P) :
    range (d.filterRow G ∘ s) = range (d.filterRow G) := by
  refine Subset.antisymm (range_comp_subset_range _ _) ?_
  rintro _ ⟨a,rfl⟩
  obtain ⟨i,e⟩ := f a
  refine ⟨i,Set.ext fun m => ?_⟩
  have ua := (Visible.row d a m).event
  have ub := (Visible.row d (s i) m).event
  exact ⟨fun h => Space.Hit.mono h ub ua (e m).2,fun h => Space.Hit.mono h ua ub (e m).1⟩

theorem Responses.single {c : Word ≃ ℕ} (r : d.Responses X G)
    (f : d.Complete s) (hg : d.stage.site.GroundGeneric G)
    (mask : ∀ i, z.1 (c.symm i) = true ↔ d.stage.Hit G (d.seed i))
    (profile : ∀ i, z.2 i = true ↔ d.stage.Hit G (d.answer (s i).val))
    (tests : ∀ i m, T i z m = true ↔ m ∈ d.filterRow G (s i)) :
    d.Single s c.toEmbedding T X z := by
  classical
  obtain ⟨cov,⟨w,mw,free,answer⟩,returns⟩ := r
  have rows : Law.testSet T z = d.filterRow G ∘ s := funext fun i => Set.ext (tests i)
  have cover : range (Law.testSet T z) = reals (d.stage.site.ext G) := by
    rw [rows,f.filter_range,cov]
  have bit (i) : Law.testSet T z i ∈ w ↔ z.2 i = true := by
    rw [rows,Function.comp_apply,answer,profile]
  have same : answerFamily T z = w := by
    ext A
    constructor
    · rintro ⟨i,rfl,e⟩
      exact (bit i).mpr e
    intro h
    obtain ⟨i,rfl⟩ := cover.symm.subset (free.subset h)
    exact ⟨i,rfl,(bit i).mp h⟩
  subst w
  refine ⟨?_,G,hg,tests,?_,cover,mw,free,bit,?_,fun _ hy => answerFamily.pseudo hy⟩
  · apply Law.realizer_iff.mpr
    intro L
    apply infinite_of_forall_exists_gt
    intro b
    obtain ⟨m,mx,le,ok⟩ := returns (L.image s) (b+1)
    refine ⟨m,⟨mx,fun i hi => Bool.eq_iff_iff.mpr ?_⟩,le⟩
    exact ((tests i m).trans (ok _ (Finset.mem_image_of_mem _ hi))).trans (profile i).symm
  · obtain ⟨t,_,_,u,mu,h⟩ := d.charts
    refine ⟨_,t.row_mem d.model hg mu,Set.ext fun a => ?_⟩
    apply ((h G).1 (c a)).trans
    rw [← mask,Equiv.symm_apply_apply]
    rfl
  · intro i j e
    exact Bool.eq_iff_iff.mpr ((profile i).trans (by rw [e]; exact (profile j).symm))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
