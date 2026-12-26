module

public import Idempotent_Ultrafilters.StrongEquivalence
public import Idempotent_Ultrafilters.CollapseCriterion
public import Idempotent_Ultrafilters.CompareBranches
public import Idempotent_Ultrafilters.CompareStage

/-! # Collapse criterion from an internal regular strong limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K X Y a b : V}

/-- The ground is a countable transitive model. Regularity, cardinality
and the power-set bound concern its own sets and maps. -/
theorem StrongLimit.collapse (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) :
    ∃ W : Set V, W.Countable ∧ ∃ m : Collapse.Models M W K,
      RamseyDomain (realInner W) ∧ UniformDomain (realInner W) ∧
      (∀ F : Set (Reservoir (realInner W)), Generic F →
        (HasIdempotent ((reservoirSite m.lower).ext F) ↔
          ∃ J, EndpointIdeal (realInner W) J)) := by
  obtain ⟨D,d⟩ := e.cut h hc
  obtain ⟨G,hg,c,m⟩ := Collapse.build_models d h hm hc
  exact ⟨_,c,m,Collapse.ramsey d h hm hc hg,Collapse.uniform d h hm hc hg,
    Collapse.criterion d h hm hc hg⟩

theorem StrongLimit.separation_of_no_ideal (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M)
    (hn : ∀ W : Set V, W.Countable → Collapse.Models M W K → RamseyDomain (realInner W) →
      UniformDomain (realInner W) → ¬ ∃ J, EndpointIdeal (realInner W) J) :
    ∃ A B : Set V, ∃ U : Mixed.Family, A.Countable ∧ B.Countable ∧ SeparationPair A B U := by
  obtain ⟨W,c,m,r,u,_⟩ := e.collapse h hm hc
  obtain ⟨F,_,ca,_,B,cb,p⟩ := m.separation c r u (hn W c m r u)
  exact ⟨_,_,_,ca,cb,p⟩

end Idempotent_Ultrafilters.Universe
