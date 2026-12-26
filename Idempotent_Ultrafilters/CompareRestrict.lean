module

public import Idempotent_Ultrafilters.CompareStable

/-! # Restriction of an idempotent to a smaller real domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Binary Set

variable {U Q : Mixed.Family}

theorem restrict_idempotent (h : TransitiveZF M) (sub : M ⊆ N)
    (hu : family U ∈ M) (hs : U ⊆ reals M) (hf : Mixed.FreeOn (reals N) Q)
    (hi : Mixed.IdempotentOn (reals N) Q)
    (eq : ∀ A ∈ reals M, A ∈ U ↔ A ∈ Q) :
    Mixed.FreeOn (reals M) U ∧ Mixed.IdempotentOn (reals M) U := by
  refine ⟨⟨hs,(eq _ (univ_real h)).mpr hf.univ,fun e => hf.empty ((eq _ (hs e)).mp e),
    ?_,?_,?_,?_⟩,?_⟩
  · intro A B a b e
    exact (eq _ b).mpr (hf.upward ((eq _ (hs a)).mp a) (sub b) e)
  · intro A B a b
    exact (eq _ (inter_mem_reals h (hs a) (hs b))).mpr
      (hf.inter ((eq _ (hs a)).mp a) ((eq _ (hs b)).mp b))
  · intro A a
    exact (hf.either _ (sub a)).imp (eq _ a).mpr (eq _ (compl_mem_reals h a)).mpr
  · intro i e
    exact hf.free i ((eq _ (hs e)).mp e)
  · intro A a
    change A ∈ U ↔ traceOf U A ∈ U
    have e : traceOf U A = traceOf Q A := Set.ext fun i => eq _ (shift_mem h a i)
    rw [eq A a,eq _ (trace_mem h hu a),e]
    exact hi A (sub a)

end Idempotent_Ultrafilters.Universe
