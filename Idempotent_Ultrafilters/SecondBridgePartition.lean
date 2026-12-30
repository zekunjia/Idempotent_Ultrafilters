module

public import Idempotent_Ultrafilters.SecondBridgePCode

/-! # Exact agreement of the two query lists with the signed trace

The oracle is arbitrary. Induction is used only for the numerical list
and bounded-search routines, never for an externally chosen predicate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open PRCode

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem part_spec (b : Bool) (t : A) (P : A → Prop) :
    (∀ i, M.Lt i (M.length history (M.unary (part b) t)) → P (M.entry (M.unary (part b) t) i)) ↔
    ∀ i, M.Lt i (M.length history t) → M.binary (signTest b) t i = M.zero →
      P (M.traceKey (M.pair t i)) := by
  rw [part_eq M h]
  split
  · rename_i e
    rw [first_eq] at e
    rw [h.history_lists.length_zero h]
    constructor
    · intro _ i r v
      exact (r (e ▸ h.find_le v (M.length history t))).elim
    · intro _ i r
      exact (r (h.zero_le i)).elim
  · rename_i e
    obtain ⟨u,v⟩ := h.find_bounds (signTest b) t (M.length history t)
    rw [← first_eq] at u v
    have valid := h.lt_of_ne u e
    have ok := v.resolve_left e
    rw [h.history_lists.length_build h (fun _ _ => trivial)]
    have value (i : A) (r : M.Lt i (M.length history t)) :
        M.entry (M.build history (chosenKey b) t (M.length history t)) i =
          M.binary (chosenKey b) t i :=
      h.history_lists.read_build h (fun _ _ => trivial) r
    constructor
    · intro a i r y
      have d := a i r
      rw [value i r,chosen_eq,y,M.branch_zero] at d
      exact d
    · intro a i r
      rw [value i r,chosen_eq]
      by_cases y : M.binary (signTest b) t i = M.zero
      · rw [y,M.branch_zero]
        exact a _ r y
      · rw [h.branch_ne y]
        exact a _ valid ok

def Agrees (M : Model A) (Y : A → Prop) (t : A) : Prop :=
  (∀ i, M.Lt i (M.length history (M.unary (part true) t)) →
    Y (M.entry (M.unary (part true) t) i)) ∧
  (∀ i, M.Lt i (M.length history (M.unary (part false) t)) →
    ¬ Y (M.entry (M.unary (part false) t) i))

theorem agrees_iff (Y : A → Prop) (t : A) :
    Agrees M Y t ↔ ∀ i, M.markRange (M.pair t i) = M.zero →
      (Y (M.traceKey (M.pair t i)) ↔ M.markYes (M.pair t i) = M.zero) := by
  rw [Agrees,part_spec h true t Y,part_spec h false t (fun j => ¬ Y j)]
  simp only [positive,negative,h.bar_iff,h.markRange_pair]
  exact ⟨fun ⟨p,n⟩ i r => ⟨not_imp_not.mp (n i r),p i r⟩,
    fun a => ⟨fun i r => (a i r).mpr,fun i r => mt (a i r).mp⟩⟩

end Idempotent_Ultrafilters.Higher.Second.Bridge
