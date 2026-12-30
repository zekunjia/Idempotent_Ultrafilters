module

public import Idempotent_Ultrafilters.RegularLebesgueConverse

/-!
# The completed fair-coin measure of an internal family

Different pairs of coded bounds need agree only on the model's own
reals. Reflection forces every lower bound to lie in every upper
bound even in the ambient Cantor space. Thus all choices between
them agree almost everywhere for the ambient fair-coin law.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set MeasureTheory

variable {M : Set V} {A B : Mixed.Family} {F G F' G' S T : Set (ℕ → Bool)}

theorem BorelHulls.cross (d : BorelHulls M A F G) (e : BorelHulls M B F' G')
    (h : TransitiveZF M) (dc : DependentChoice M) (ab : A ⊆ B) : F ⊆ G' := by
  obtain ⟨K,c,_,u⟩ := coded_closed h dc d.lowerCode
  obtain ⟨r,mr,read⟩ := e.upperCode
  intro x hx
  rw [← u,mem_iUnion] at hx
  obtain ⟨i,a⟩ := hx
  by_contra neg
  obtain ⟨j,nj⟩ := not_forall.mp (mt (read x).mp neg)
  obtain ⟨p,mp,test⟩ := miss_code h mr j
  obtain ⟨Y,my,cY,tY⟩ := Sample.Certificate.reflect h dc mp (c i).1
    ((test _).mpr nj) ((body_iff _ _).mp a)
  obtain ⟨y,rfl⟩ := bits_onto Y
  have fy : y ∈ F := u ▸ mem_iUnion.mpr ⟨i,(body_iff _ _).mpr tY⟩
  have gy := e.outside y my (ab (d.inside y my fy))
  exact (test _).mp cY (((read y).mpr gy) j)

theorem BorelHulls.lower_ae (d : BorelHulls M A F G) (l : F ⊆ S) (u : S ⊆ G) :
    F =ᵐ[coin] S := ae_eq_set.mpr
  ⟨by rw [sdiff_eq_empty.mpr l,measure_empty],
    measure_mono_null (sdiff_subset_sdiff u subset_rfl) d.null⟩

theorem BorelHulls.completed (d : BorelHulls M A F G) (l : F ⊆ S) (u : S ⊆ G) :
    NullMeasurableSet S coin ∧ coin F = coin.completion S ∧ coin.completion S = coin G := by
  have m := MeasurableSet.of_compl d.lower.measurableSet
  refine ⟨m.nullMeasurableSet.congr (d.lower_ae l u),?_⟩
  rw [Measure.coe_completion]
  exact measure_eq_measure_of_between_null_sdiff l u d.null

theorem BorelHulls.unique (d : BorelHulls M A F G) (e : BorelHulls M A F' G')
    (h : TransitiveZF M) (dc : DependentChoice M)
    (l : F ⊆ S) (u : S ⊆ G) (l' : F' ⊆ T) (u' : T ⊆ G') :
    S =ᵐ[coin] T ∧ coin.completion S = coin.completion T := by
  have a : F =ᵐ[coin] F' := ae_eq_set.mpr
    ⟨measure_mono_null (sdiff_subset_sdiff (d.cross e h dc subset_rfl) subset_rfl) e.null,
      measure_mono_null (sdiff_subset_sdiff (e.cross d h dc subset_rfl) subset_rfl) d.null⟩
  have r := (d.lower_ae l u).symm.trans (a.trans (e.lower_ae l' u'))
  exact ⟨r,by rw [Measure.coe_completion]; exact measure_congr r⟩

/-- Extend the internal family between the two hulls. This does not
identify the family with its (possibly externally countable) trace. -/
theorem BorelHulls.representative (d : BorelHulls M A F G) :
    ∃ S, F ⊆ S ∧ S ⊆ G ∧
      (∀ x, bits x ∈ reals M → (x ∈ S ↔ bits x ∈ A)) ∧
      NullMeasurableSet S coin ∧ coin F = coin.completion S ∧ coin.completion S = coin G := by
  let S := F ∪ {x | bits x ∈ reals M ∧ bits x ∈ A}
  have l : F ⊆ S := subset_union_left
  have u : S ⊆ G := union_subset d.nested (fun x m => d.outside x m.1 m.2)
  exact ⟨S,l,u,fun x m => ⟨fun t => t.elim (d.inside x m) And.right,
    fun a => Or.inr ⟨m,a⟩⟩,d.completed l u⟩

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
