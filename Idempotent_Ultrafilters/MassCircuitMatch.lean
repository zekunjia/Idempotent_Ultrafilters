module

public import Idempotent_Ultrafilters.MassCircuitEval

/-! # Changing the numbering of instructions does not change their values -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

/-- A shared subtree may be copied or reindexed in two different programs.
The relation only concerns the portions reached from the two roots. -/
def Matches (p q : V) (a b : ℕ) : Prop :=
  ∃ r : ℕ → ℕ → Prop, r a b ∧ ∀ i j, r i j →
    opcode p i = opcode q j ∧
    (opcode p i = 1 → port p i 0 = port q j 0) ∧
    (2 ≤ opcode p i → ∀ m, r (port p i m) (port q j m))

variable {d : System N W v R} {p q x y : V} {a b : ℕ}

theorem matches_refl (p : V) (a : ℕ) : Matches p p a a :=
  ⟨Eq,rfl,by rintro i _ rfl; exact ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem Matches.agree (e : Matches p q a b) (hx : Solves d p x)
    (hy : Solves d q y) (wf : WellFounded (edge p)) :
    readAt x a = readAt y b ∧ (2 ≤ opcode p a → inputs p a x = inputs q b y) := by
  obtain ⟨r,h,hr⟩ := e
  induction a using wf.induction generalizing b with
  | h i ih =>
    obtain ⟨op,base,child⟩ := hr i b h
    have t (hi : 2 ≤ opcode p i) : inputs p i x = inputs q b y :=
      congrArg omegaGraph (funext fun m => (ih _ ⟨hi,m,rfl⟩ (child hi m)).1)
    refine ⟨?_,t⟩
    rw [hx i,hy b,step,step,← op]
    by_cases u : opcode p i = 0
    · simp [u]
    by_cases v : opcode p i = 1
    · simp [v,base v]
    simp only [ite_eq_right u,ite_eq_right v,t (by omega)]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
