module

public import Idempotent_Ultrafilters.CollapseRamsey
public import Idempotent_Ultrafilters.CollapseModels

/-! # Complete Ramsey regularity in the ordinal-real inner model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem completely_ramsey (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := realInner ((site h e.height).ext G)
    ∀ X : Mixed.Family, family X ∈ N → ∀ s : Set ℕ, s.Finite →
      ∀ A ∈ reals N, A.Infinite → (∀ i ∈ s, ∀ j ∈ A, i < j) →
        ∃ B ∈ reals N, B ⊆ A ∧ B.Infinite ∧ ∀ E ∈ reals N, E ⊆ B → E.Infinite →
          (s ∪ E ∈ X ↔ s ∪ B ∈ X) := by
  let W := (site h e.height).ext G
  have ww := (site h e.height).generic_extension h hg
  intro N X hX s hs
  rw [show reals N = reals W from realInner.same_reals ww]
  intro A ha hi lt
  have hd := (top W (seedParams W) 0).mem (hull_expr (inner_hull hX))
  obtain ⟨x,hx,φ,he⟩ := pack_named ww seedParams.empty seedParams.pair hd
  obtain ⟨a,h₁,hxa⟩ := parameter_stage e h hc hg hx
  obtain ⟨b,h₂,hAb⟩ := real_stage e h hc hg ha
  obtain ⟨c,h₃,ac,bc⟩ := common_bound e h₁ h₂
  obtain ⟨B,hb,ba,bi,hom⟩ := homogeneous e h hm hc hg h₃ (stage_up e h hg h₁ h₃ ac hxa) φ
    ⟨s,hs,A,stage_up e h hg h₂ h₃ bc hAb,hi,lt⟩
  have iff_mem : ∀ E ∈ reals W, s ∪ E ∈ X ↔ φ.sat W (args x (real (s ∪ E))) :=
    fun E hE => mem_family.symm.trans (he _ (union_real ww (Two.finite_real ww hs) hE))
  exact ⟨B,hb,ba,bi,fun E hE eb ei =>
    (iff_mem E hE).trans ((hom E hE eb ei).trans (iff_mem B hb).symm)⟩

theorem ramsey (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    RamseyDomain (realInner ((site h e.height).ext G)) := by
  intro X hX A ha hi
  simpa only [Set.empty_union] using
    completely_ramsey e h hm hc hg X hX ∅ Set.finite_empty A ha hi (fun _ hi => hi.elim)

end Collapse

end Idempotent_Ultrafilters.Universe
