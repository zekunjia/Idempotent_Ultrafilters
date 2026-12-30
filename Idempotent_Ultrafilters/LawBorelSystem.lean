module

public import Idempotent_Ultrafilters.LawBorelSelector

/-!
# A common full-measure delta-G region for the addressed reading

The code belongs to the larger model, but membership on every ambient
sample, internal or otherwise, suffices for a one-sample certificate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll

open ForcingName Set Words MeasureTheory Filter

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {d : System N W v R}
  (l : d.ListAll)

set_option synthInstance.maxSize 512

theorem certified_region {s : ℕ → Member d.B} (hm : N.Countable) (hw : TransitiveZF W)
    (dc : DependentChoice W) (sub : N ⊆ W)
    (sb : SmallSet W d.B) (sc : SmallSet W d.stage.site.carrier)
    (sp : SmallSet W (internalPower N d.stage.site.carrier)) (hu : univ ∈ v)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (sel : ∀ {p : ℕ → d.stage.P}, omegaGraph (fun j => d.stage.site.code (p j)) ∈ W →
      ∃ g, MapCode W g ∧ ∀ᵐ y ∂d.law.toMeasure, ∀ i,
        g i ∈ Rel.Profile.Tag.raw (sample numbers.toEmbedding s y) ↔ p i ∈ d.filter y) :
    ∃ r ∈ reals W, (d.law.map (sample numbers.toEmbedding s)).toMeasure (Sample.region r) = 1 ∧
      ∀ z ∈ Sample.region r,
        ∃ H : Set d.stage.P, d.stage.site.GroundGeneric H ∧ d.Responses univ H ∧
          (∀ i, z.1 (numbers.symm i) = true ↔ d.stage.Hit H (d.seed i)) ∧
          ∀ i, z.2 i = true ↔ d.stage.Hit H (d.answer (s i).val) := by
  obtain ⟨t,tb,full,D,idx,chart,good⟩ := d.ae_board hm hw dc sub sb sc sp numbers s hu
  let T := d.stage.site.rebase d.model hw sub
  obtain ⟨g,mg,sel⟩ := sel idx.1
  obtain ⟨r,mr,eq⟩ := D.check_code T d.model hw sub idx ms mg
  have es (i) : (s i).val ∈ t.labels := tb.symm ▸ (s i).property
  refine ⟨r,mr,?_,?_⟩
  · apply (mem_ae_iff_prob_eq_one (Sample.region_gdelta r).measurableSet).mp
    apply (ae_map_iff (sample_measurable numbers.toEmbedding s).aemeasurable
      (Sample.region_gdelta r).measurableSet).mpr
    filter_upwards [good,sel] with y ok selected
    obtain ⟨gen,seed,ans,ret⟩ := ok
    apply (eq _).mpr
    apply D.checked_of_generic d.model hw sub es gen selected _ _ ret
    · intro i
      rw [Rel.Profile.Tag.even_bit]
      exact seed i
    intro i
    rw [Rel.Profile.Tag.odd_bit]
    exact ans i
  intro z hz
  obtain ⟨gen,a,b,ret⟩ := D.generic_of_checked d.model hw sub es ((eq _).mp hz)
  let H := D.decoded g (Rel.Profile.Tag.raw z)
  have resp := d.responses_of_chart tb full D H gen (chart H).2 ret
  have seed (i : ℕ) : z.1 (numbers.symm i) = true ↔ d.stage.Hit H (d.seed i) :=
    ((Rel.Profile.Tag.even_bit z i).symm.trans (a i)).trans ((chart H).1 i)
  have ans (i : ℕ) : z.2 i = true ↔ d.stage.Hit H (d.answer (s i).val) :=
    ((Rel.Profile.Tag.odd_bit z i).symm.trans (b i)).trans ((chart H).2 (s i)).1
  exact ⟨H,gen,resp,seed,ans⟩

theorem region_of_small (hm : N.Countable) (hw : TransitiveZF W)
    (dc : DependentChoice W) (sub : N ⊆ W)
    (sb : SmallSet W d.B) (sc : SmallSet W d.stage.site.carrier)
    (sp : SmallSet W (internalPower N d.stage.site.carrier)) (hu : univ ∈ v) :
    ∃ r ∈ reals W, (l.law numbers).toMeasure (Sample.region r) = 1 ∧
      ∀ z ∈ Sample.region r,
        d.Single l.pos numbers.toEmbedding (Rel.Profile.Tag.reading l.address) univ z := by
  obtain ⟨r,mr,big,hit⟩ := certified_region hm hw dc sub sb sc sp hu (l.available_pos hw sub)
    (fun mp => l.selector_hits hw sub hm hu mp)
  refine ⟨r,mr,big,fun z hz => ?_⟩
  obtain ⟨H,gen,resp,seed,ans⟩ := hit z hz
  exact resp.single (c := numbers) l.complete gen seed ans (l.reading_on_filter resp ans)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll
