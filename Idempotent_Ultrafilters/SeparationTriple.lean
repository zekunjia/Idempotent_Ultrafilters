module

public import Idempotent_Ultrafilters.StrongSeparation
public import Idempotent_Ultrafilters.FragmentChoice

/-! # Three transitive models from a single inaccessible hypothesis -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open RelativeL

theorem constructible_countermodel (h : TransitiveZF M) :
    let L := build M ∅
    TransitiveZF L ∧ InternalChoice L ∧ build L ∅ = L ∧
      HasPlainIdempotent L ∧ ¬ HasWitness L := by
  have tr : (∅ : V).IsTransitive := by intro _ e; simp at e
  have z := build_zf h h.empty tr
  have hl := Fragment.constructible_fixed h
  have ch := Fragment.constructible_choice z hl
  exact ⟨z,ch,hl,Fragment.of_constructible z (ch.dependentChoice z) hl⟩

/-- Both sides of mixed nondefinability, and the failure of the
ultrafilter implication, for the real domains of the respective models. -/
theorem StrongLimit.three_models (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) :
    ∃ L A B : Set V, L.Countable ∧ A.Countable ∧ B.Countable ∧
      TransitiveZF L ∧ InternalChoice L ∧ build L ∅ = L ∧ HasPlainIdempotent L ∧
      ¬ HasWitness L ∧
      TransitiveZF A ∧ DependentChoice A ∧ HasFree A ∧ ¬ HasIdempotent A ∧
      TransitiveZF B ∧ InternalChoice B ∧ ContinuumHypothesis B ∧ HasWitness B ∧
      ∃ U, SeparationPair A B U := by
  obtain ⟨A,B,ca,cb,U,p,d⟩ := e.separation_pair h hm hc
  obtain ⟨z,c,l,f,n⟩ := constructible_countermodel h
  exact ⟨_,A,B,hm.mono (build_sub h h.empty),ca,cb,z,c,l,f,n,p.lower,p.dependent,
    ⟨U,p.contains,p.free⟩,p.no_idempotent,p.upper,p.choice,p.continuum,d,U,p⟩

end Idempotent_Ultrafilters.Universe
