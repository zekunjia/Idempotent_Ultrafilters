module

public import Idempotent_Ultrafilters.SampleGenericAntichain
public import Idempotent_Ultrafilters.SampleBoardExists
public import Idempotent_Ultrafilters.SampleFacts

/-!
# Enumerating predense options

Internal countability of the coded maximal antichains suffices to replace
a dense request by a sequence of options in the ground model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] (S : Site B I)

/-- Restrict any code for a set of conditions to the carrier. -/
theorem labels_of_coded (h : TransitiveZF B) {A : Set I}
    (ha : S.Coded (fun q => q ∈ A)) : S.labels A ∈ B := by
  obtain ⟨t,ht,et⟩ := ha
  obtain ⟨L,hL,eL⟩ := ((first B 0).mem (Term.param ht)).separate h S.inside
  have eq : S.labels A = L := by
    apply ZFSet.ext
    intro x
    rw [labels,ZFSet.mem_range,eL,S.elements]
    constructor
    · rintro ⟨⟨q,hq⟩,rfl⟩
      exact ⟨⟨q,rfl⟩,(et q).mp hq⟩
    · rintro ⟨⟨q,rfl⟩,e⟩
      exact ⟨⟨q,(et q).mpr e⟩,rfl⟩
  rwa [eq]

theorem options [Nonempty I] (h : TransitiveZF B) (hc : InternalChoice B)
    (ccc : ∀ A, S.MaximalFamily A → SmallSet B (S.labels A))
    {D : Set I} (hd : S.Coded (fun q => q ∈ D)) (den : Dense D) :
    ∃ p : ℕ → I, omegaGraph (fun i => S.code (p i)) ∈ B ∧
      (∀ i, p i ∈ D) ∧ ∀ q, ∃ i, Together q (p i) := by
  obtain ⟨A,sub,ha⟩ := S.maximal_inside h hc hd den
  obtain ⟨a,ea,_⟩ := ha.cover (Classical.arbitrary I)
  obtain ⟨f,hf,ef,onto⟩ := (ccc A ha).listing h (hc.dependentChoice h)
    (S.labels_of_coded h ha.coded) (S.code_mem_labels ea)
  choose p ep using fun i => ZFSet.mem_range.mp (ef i)
  refine ⟨fun i => (p i).val,?_,fun i => sub (p i).property,?_⟩
  · rwa [show (fun i => S.code (p i).val) = f from funext ep]
  · intro q
    obtain ⟨r,er,t⟩ := ha.cover q
    obtain ⟨i,ei⟩ := onto _ (S.code_mem_labels er)
    have eq : (p i).val = r := S.inj ((ep i).trans ei)
    exact ⟨i,show Together q (p i).val from eq.symm ▸ t⟩

/-- A filter generic over the ground meets the actual range, by
meeting the downward saturation of its codes. -/
theorem hit_options (h : TransitiveZF B) {G : Set I} (hg : S.GroundGeneric G)
    {p : ℕ → I} (hp : omegaGraph (fun i => S.code (p i)) ∈ B)
    (predense : ∀ q, ∃ i, Together q (p i)) : ∃ i, p i ∈ G := by
  let t := ZFSet.range (fun i => S.code (p i))
  have den : Dense {q | S.code q ∈ S.down t} := by
    intro q
    obtain ⟨i,r,rq,ri⟩ := predense q
    exact ⟨r,(S.code_down t r).mpr ⟨p i,ri,ZFSet.mem_range.mpr ⟨i,rfl⟩⟩,rq⟩
  obtain ⟨q,hq,e⟩ := (S.hit_down hg.1 t).mp
    (hg.2 _ (S.down_mem h (Fusion.range_mem h hp)) den)
  obtain ⟨i,ei⟩ := ZFSet.mem_range.mp e
  exact ⟨i,(S.inj ei).symm ▸ hq⟩

end Idempotent_Ultrafilters.Universe.Site
