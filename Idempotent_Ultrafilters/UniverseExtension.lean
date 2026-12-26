module

public import Idempotent_Ultrafilters.UniverseNames
public import Idempotent_Ultrafilters.UniverseCatalogue
public import Idempotent_Ultrafilters.UniverseEncoding

/-! # Real preservation and selectivity in an evaluated name domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set ForcingName ForcingName.Formula

variable {M : Set V} {D : Set (Name (Reservoir M))} {G : Set (Reservoir M)}

theorem countable_reservoirs (hc : M.Countable) : Countable (Reservoir M) := by
  let : Countable M := hc.to_subtype
  let f : Reservoir M → M := fun p => ⟨real p.val,p.mem⟩
  apply Function.Injective.countable (f := f)
  intro p q e
  have he : p.val = q.val := real_inj (congrArg Subtype.val e)
  cases p
  cases q
  congr

/-- The countability used to meet a collection of tests is external.
Dependent choice in the ground universe is used for internal fusion. -/
theorem RealNames.real_preserving (hr : RealNames M D) (h : TransitiveZF M)
    (hc : DependentChoice M) (hd : ClosedNames D) (hg : Generic G)
    (hm : Meets G (catalogue D)) :
    TransitiveZF (model D G) ∧ M ⊆ model D G ∧ reals M = reals (model D G) ∧
    family (genericFamily G) ∈ model D G ∧ family (genericFamily G) ∉ M ∧
    SelectiveOn (model D G) (genericFamily G) ∧ HasFree (model D G) := by
  have hn := hd.extension hg.1 hm
  have e := hr.same h hc hg hm
  have hs := (selective_iff h hn e _).mp (hg.selective h)
  exact ⟨hn,hr.includes hg,e,hr.adds hg,hg.new h,hs,_,hr.adds hg,hs.1⟩

theorem RealNames.exists_over (hr : RealNames M D) (h : TransitiveZF M)
    (hc : DependentChoice M) (hd : ClosedNames D) (hm : M.Countable)
    (hdom : D.Countable) (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G ∧ Meets G (catalogue D) ∧
      TransitiveZF (model D G) ∧ M ⊆ model D G ∧ reals M = reals (model D G) ∧
      family (genericFamily G) ∈ model D G ∧ family (genericFamily G) ∉ M ∧
      SelectiveOn (model D G) (genericFamily G) ∧ HasFree (model D G) := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  have hcata := catalogue_countable_of_hereditary hdom hd.hereditary
  have hden : ∀ D' ∈ reservoirTests M ∪ catalogue D, Dense D' := by
    rintro _ (e | e)
    · exact e.1
    · exact catalogue_dense _ e
  obtain ⟨G,hg,hp,he⟩ := exists_filter p ((tests_countable hm).union hcata) hden
  have hgen : Generic G := ⟨hg,fun _ ht => he _ (Or.inl ht)⟩
  have hme : Meets G (catalogue D) := fun _ ht => he _ (Or.inr ht)
  exact ⟨G,hgen,hp,hme,hr.real_preserving h hc hd hgen hme⟩

end Idempotent_Ultrafilters.Universe
