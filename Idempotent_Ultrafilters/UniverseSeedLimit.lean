module

public import Idempotent_Ultrafilters.UniverseSeed

/-! # The limits of closure under names for reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName ForcingName.Formula

variable {M : Set V}

theorem seed_not_zf (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) :
    ¬ TransitiveZF (model (seed M) G) := by
  intro hn
  have he := (seed_names h hm).adds hg
  have hh := hn.pairing _ he _ he
  have hx : family (genericFamily G) ∈ ({family (genericFamily G),family (genericFamily G)} : V) :=
    ZFSet.mem_pair.mpr (Or.inl rfl)
  rw [seed_value h hm hc hg] at hh
  rcases hh with heq | hmem
  · exact ZFSet.mem_irrefl _ (heq ▸ hx)
  exact hg.new h (h.transitive hmem hx)

theorem seed_extension (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G ∧ Meets G (catalogue (seed M)) ∧
      model (seed M) G = insert (family (genericFamily G)) M ∧
      family (genericFamily G) ∉ M ∧ reals M = reals (model (seed M) G) ∧
      SelectiveOn M (genericFamily G) ∧ ¬ TransitiveZF (model (seed M) G) := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  have hd := catalogue_countable_of_hereditary (seed_countable hm) (seed_hereditary h)
  obtain ⟨G,hg,hp,he⟩ := exists_filter p ((tests_countable hm).union hd) (by
    rintro _ (e | e)
    · exact e.1
    · exact catalogue_dense _ e)
  have hgen : Generic G := ⟨hg,fun _ ht => he _ (Or.inl ht)⟩
  have hme : Meets G (catalogue (seed M)) := fun _ ht => he _ (Or.inr ht)
  exact ⟨G,hgen,hp,hme,seed_value h hm hc hgen,hgen.new h,(seed_names h hm).same h hc hgen hme,
    hgen.selective h,seed_not_zf h hm hc hgen⟩

end Idempotent_Ultrafilters.Universe
