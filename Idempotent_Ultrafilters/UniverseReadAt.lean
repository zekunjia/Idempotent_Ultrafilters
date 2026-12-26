module

public import Idempotent_Ultrafilters.UniverseSmall
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.SetFinite

/-! # Uniform access to variable graph codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

open scoped Classical

/-- A malformed graph is treated as the empty partial map. -/
noncomputable def checkedGraph (s : V) : V := if Functional s then s else ∅

theorem checkedFunctional (s : V) : Functional (checkedGraph s) := by
  unfold checkedGraph
  split
  · assumption
  · exact fun _ _ _ ha => (ZFSet.notMem_empty _ ha).elim

noncomputable def readAt (s : V) (i : ℕ) : V := applyGraph (checkedGraph s) (nat i)

theorem Term.readAt {k : ℕ} {s : Env k → V} (hs : Term M s)
    {i : Env k → ℕ} (hi : Number M i) (h : TransitiveZF M) :
    Term M fun v => Universe.readAt (s v) (i v) := by
  have ht : Term M (fun v => checkedGraph (s v)) := by
    apply Term.of_graph
    · intro v hv
      unfold checkedGraph
      split
      · exact hs.closed v hv
      · exact h.empty
    have d := functional_def h hs.weaken
    apply ((d.and ((first M k).eq hs.weaken)).or
      (d.neg.and ((first M k).eq (Term.param h.empty)))).congr
    intro v _
    change _ ↔ v 0 = checkedGraph (s (drop v))
    by_cases e : Functional (s (drop v)) <;> simp [checkedGraph,e]
  exact ht.app hi h (fun _ _ => checkedFunctional _)

@[simp] theorem readAt_graph (s : ℕ → V) (i : ℕ) : readAt (omegaGraph s) i = s i := by
  rw [readAt,checkedGraph,ite_eq_left (Diagonal.functional s)]
  exact (Diagonal.functional s).apply_eq (by simp)

end Idempotent_Ultrafilters.Universe
