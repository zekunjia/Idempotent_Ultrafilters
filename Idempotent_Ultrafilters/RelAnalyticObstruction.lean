module

public import Idempotent_Ultrafilters.RelGeneration
public import Idempotent_Ultrafilters.RelAnalytic
public import Idempotent_Ultrafilters.RelAnalyticRelation
public import Idempotent_Ultrafilters.RelAnalyticRepresent

/-! # Obstruction to dense analytic witnesses in a countable model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Analytic Binary

variable {J : Mixed.Family} {D : Set ℕ} {Γ : Bool → V}

/-- Even an analytic representation of just the positive sign is enough.
The real-preserving extension adds a selective ultrafilter but does not
add any branches to the projected relation. -/
theorem no_tree_witness (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hj : EndpointIdeal M J) (hd : D ∈ reals M) (hi : D.Infinite)
    (hw : WitnessRule M J D Γ) {c : V} (mc : c ∈ M)
    (ep : ∀ A ∈ reals M, ∀ Y ∈ reals M,
      Y.Infinite → (RelWitness Γ true A Y ↔ Projects M (Branches c) A Y)) : False := by
  obtain ⟨N,_,ac,_,p,q,ext,_,sp,wq,fq,iq,_,_,e⟩ := hw.extension h hm hc hj hd hi
  apply Computed.not_idempotent (p := p) _ ext.zf ac ext.selective ext.added fq iq
  apply of_analytic ext.zf ac ext.selective ext.added (of_free wq fq)
    (branches_internal ext.zf (ext.includes mc)) (branches_closed N c)
  intro A ha
  rw [(e _ ha).1]
  have ma : A ∈ reals M := ext.same.symm ▸ ha
  exact exists_congr fun Y => and_congr_right fun hy =>
    (ep A ma Y (sp hy) (Pure.large_infinite ext.zf ext.selective.1 hy)).trans
      (projects_iff h ext.zf ext.same (Branches c) A Y)

/-- An internal closed relation cannot project to a sound positive
decision that is dense together with the genuine negative decisions
of an endpoint ideal, even below just one infinite reservoir. -/
theorem no_analytic_witness (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hj : EndpointIdeal M J) (hd : D ∈ reals M) (hi : D.Infinite)
    {P : Predicate} (defP : Internal M P) (clP : PrefixClosed M P)
    (sound : ∀ A ∈ reals M, ∀ Y ∈ reals M, Y.Infinite →
      Projects M P A Y → (high ⁻¹' Y) \ A ∈ J)
    (dense : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
      ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧
        (Projects M P A Y ∨ (high ⁻¹' Y) ∩ A ∈ J)) : False := by
  obtain ⟨Γ,hΓ,eΓ⟩ := witness_code h hj defP
  have hw : WitnessRule M J D Γ := by
    refine ⟨hΓ,fun e A ha Y hy he => ((eΓ e A ha Y hy).mp he).1,?_,?_,?_⟩
    · intro A ha Y hy he
      have p := (eΓ true A ha Y hy).mp he
      exact sound A ha Y hy p.1 p.2
    · intro A ha Y hy he
      exact ((eΓ false A ha Y hy).mp he).2
    · intro A ha X hx s i
      obtain ⟨Y,hy,sub,yi,pass⟩ := dense A ha X hx s i
      exact ⟨Y,hy,sub,pass.imp (fun p => (eΓ true A ha Y hy).mpr ⟨yi,p⟩)
        (fun n => (eΓ false A ha Y hy).mpr ⟨yi,n⟩)⟩
  obtain ⟨c,mc,ec⟩ := Analytic.represent h defP clP
  apply no_tree_witness h hm hc hj hd hi hw mc
  intro A ha Y hy yi
  rw [eΓ true A ha Y hy, and_iff_right yi, ite_eq_left rfl]
  exact exists_congr fun z => and_congr_right fun mz => (ec A ha Y hy z mz).symm

end Idempotent_Ultrafilters.Universe.Rel
