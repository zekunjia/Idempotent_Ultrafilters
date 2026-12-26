module

public import Idempotent_Ultrafilters.UniverseGeneric
public import Idempotent_Ultrafilters.UniverseThin

/-! # The relative ultrafilter and its action on internal functions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {G : Set (Reservoir M)}

theorem Generic.free (hg : Generic G) (h : TransitiveZF M) :
    Mixed.FreeOn (reals M) (genericFamily G) := by
  have hb := hg.base h
  apply hb.freeOn
  intro A ha
  have hc := compl_mem_reals h ha
  have u := (first M 0).toReal h
  have v : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have w : RealTerm M (fun _ : Env 1 => Aᶜ) := Term.param hc
  have hd (p : Reservoir M) : ∃ q ≤ p, q.val ⊆ A ∨ q.val ⊆ Aᶜ := by
    by_cases hi : (p.val ∩ A).Infinite
    · exact ⟨⟨_,inter_mem_reals h p.mem ha,hi⟩,Reservoir.of_subset inter_subset_left,
        Or.inl inter_subset_right⟩
    have hi' : (p.val ∩ Aᶜ).Infinite := by
      apply (p.inf.sdiff (not_not.mp hi : (p.val ∩ A).Finite)).mono
      exact fun _ hn => ⟨hn.1,fun e => hn.2 ⟨hn.1,e⟩⟩
    exact ⟨⟨_,inter_mem_reals h p.mem hc,hi'⟩,Reservoir.of_subset inter_subset_left,
      Or.inr inter_subset_right⟩
  obtain ⟨p,hp,e⟩ := hg.hit h (fun X => X ⊆ A ∨ X ⊆ Aᶜ)
    ((subsetReal h u v).or (subsetReal h u w)) hd
  have hr : p.val ∈ genericFamily G := ⟨p,hp,rfl⟩
  exact e.imp (hb.upward hr ha) (hb.upward hr hc)

def SelectiveOn (M : Set V) (U : Mixed.Family) :=
  Mixed.FreeOn (reals M) U ∧ ∀ f : ℕ → ℕ, omegaGraph (fun i => nat (f i)) ∈ M →
    ∃ A ∈ U, (∃ c, ∀ n ∈ A, f n = c) ∨ InjOn f A

theorem Generic.selective (hg : Generic G) (h : TransitiveZF M) :
    SelectiveOn M (genericFamily G) := by
  refine ⟨hg.free h,fun f hf => ?_⟩
  have hd (p : Reservoir M) : ∃ q ≤ p, (∃ c, ∀ n ∈ q.val, f n = c) ∨ InjOn f q.val := by
    obtain ⟨B,hb,hi,hs,he⟩ := thin_function h hf p.mem p.inf
    exact ⟨⟨B,hb,hi⟩,Reservoir.of_subset hs,he⟩
  obtain ⟨p,hp,e⟩ := hg.hit h (fun X => (∃ c, ∀ n ∈ X, f n = c) ∨ InjOn f X)
    (thin_def h hf ((first M 0).toReal h)) hd
  exact ⟨_,⟨p,hp,rfl⟩,e⟩

end Idempotent_Ultrafilters.Universe
