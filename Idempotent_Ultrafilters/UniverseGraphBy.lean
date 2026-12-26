module

public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-! # Graph formation with varying parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {k : ℕ}

/-- Fix the parameters of a term, leaving its first argument free. -/
theorem Term.specialize {f : Env (k+1) → V} (hf : Term M f)
    {v : Env k} (hv : ∀ i, v i ∈ M) :
    Term M (fun u : Env 1 => f (Fin.cons (u 0) v)) := by
  refine ⟨fun u hu => hf.closed _ (Definable.cons_mem (hu 0) hv),?_⟩
  obtain ⟨l,a,ha,φ,hφ⟩ := hf.graph
  let idx : Fin (k+2+l) → Fin (2+(k+l)) :=
    Fin.append (Fin.cons (Fin.castAdd (k+l) (0 : Fin 2))
      (Fin.cons (Fin.castAdd (k+l) (1 : Fin 2)) fun i : Fin k =>
        Fin.natAdd 2 (Fin.castAdd l i)))
      (fun i : Fin l => Fin.natAdd 2 (Fin.natAdd k i))
  refine ⟨k+l,Fin.append v a,?_,subst φ idx,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hv,ha]
  · intro u hu
    have e : Fin.append u (Fin.append v a) ∘ idx =
        Fin.append (Fin.cons (u 0) (Fin.cons (u 1) v)) a := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        cases j using Fin.cases with
        | zero => simp [idx]
        | succ j => cases j using Fin.cases <;> simp [idx]
      | right j => simp [idx]
    rw [sat_subst,e,← hφ _ (Definable.cons_mem (hu 0) (Definable.cons_mem (hu 1) hv))]
    simp only [Fin.cons_zero,Fin.tail_cons]
    rfl

/-- Pointwise definability, uniform in the index, gives a term for the
whole sequence. Its code is a set of ordered pairs with domain omega. -/
theorem Term.graph_by (h : TransitiveZF M) {F : Env k → ℕ → V}
    (hf : Term M (fun v : Env (k+1) => F (drop v) (Universe.num (v 0)))) :
    Term M (fun v => omegaGraph (F v)) := by
  apply Term.of_membership h
  · intro v hv
    apply omegaGraph_of_term h
    simpa only [drop_cons,Fin.cons_zero] using hf.specialize hv
  · simp only [mem_omegaGraph]
    apply exNat h
    have g : Term M (fun v : Env (k+2) => F (drop (drop v)) (Universe.num (v 0))) := by
      convert hf.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1))) using 1
      funext v
      have e : drop (v ∘ liftIndex (Fin.succ : Fin k → Fin (k+1))) = drop (drop v) := by
        funext i
        change v ((Fin.cons 0 (fun j : Fin k => j.succ.succ) : Fin (k+1) → Fin (k+2)) i.succ) = _
        rw [Fin.cons_succ]
        rfl
      rw [e]
      rfl
    exact (((first M (k+1)).num h).pair g h).eq (first M k).weaken

end Idempotent_Ultrafilters.Universe
