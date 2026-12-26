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

theorem region_of_small (hm : N.Countable) (hw : TransitiveZF W)
    (dc : DependentChoice W) (sub : N ⊆ W)
    (sb : SmallSet W d.B) (sc : SmallSet W d.stage.site.carrier)
    (sp : SmallSet W (internalPower N d.stage.site.carrier)) (hu : univ ∈ v) :
    ∃ r ∈ reals W, (l.law numbers).toMeasure (Sample.region r) = 1 ∧
      ∀ z ∈ Sample.region r,
        d.Single l.pos numbers.toEmbedding (Rel.Profile.Tag.reading l.address) univ z := by
  obtain ⟨t,tb,full,D,idx,chart,good⟩ := d.ae_board hm hw dc sub sb sc sp numbers l.pos hu
  let T := d.stage.site.rebase d.model hw sub
  have ms := l.available_pos hw sub
  obtain ⟨g,mg,sel⟩ := l.selector_hits hw sub hm hu idx.1
  obtain ⟨r,mr,eq⟩ := D.check_code T d.model hw sub idx ms mg
  have es (i) : (l.pos i).val ∈ t.labels := tb.symm ▸ (l.pos i).property
  refine ⟨r,mr,?_,?_⟩
  · apply (mem_ae_iff_prob_eq_one (Sample.region_gdelta r).measurableSet).mp
    rw [law]
    apply (ae_map_iff (sample_measurable numbers.toEmbedding l.pos).aemeasurable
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
  have ans (i : ℕ) : z.2 i = true ↔ d.stage.Hit H (d.answer (l.pos i).val) :=
    ((Rel.Profile.Tag.odd_bit z i).symm.trans (b i)).trans ((chart H).2 (l.pos i)).1
  exact resp.single (c := numbers) l.complete gen seed ans (l.reading_on_filter resp ans)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll
