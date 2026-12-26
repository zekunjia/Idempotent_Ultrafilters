module

public import Idempotent_Ultrafilters.MassCircuitSubterms
public import Idempotent_Ultrafilters.MassCircuitCoupling

/-! # Semantics of each compiled occurrence in a closed listing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

namespace Encoding

variable (E : Encoding) (c : Word ↪ ℕ) (C : Listing)

def reads (i k : ℕ) (z : Sample) : Prop :=
  Tree.holds z.1 (profile C z) (E.node (C.term i) k)

theorem decode_zero (i k : ℕ) (h : opcode (E.raw c (C.term i)) k = 0) (z : Sample) :
    ¬ E.reads C i k z := by
  unfold reads
  rw [op] at h
  cases a : E.node (C.term i) k <;> simp [a,Tree.instruction,Tree.holds] at h ⊢

theorem decode_atom (i k : ℕ) (h : opcode (E.raw c (C.term i)) k = 1) :
    ∃ w, port (E.raw c (C.term i)) k 0 = c w ∧ ∀ z, E.reads C i k z ↔ z.1 w = true := by
  rw [op] at h
  cases a : E.node (C.term i) k with
  | bit w => exact ⟨w,E.atom c _ a,fun _ => by rw [reads,a]; rfl⟩
  | _ => simp [a,Tree.instruction] at h

theorem decode_nor (i k : ℕ) (h : opcode (E.raw c (C.term i)) k = 2) (z : Sample) :
    E.reads C i k z ↔ ¬ ∃ m, E.reads C i (port (E.raw c (C.term i)) k m) z := by
  rw [op] at h
  simp only [reads,E.branch c _ (le_of_eq h.symm),node_extend]
  cases a : E.node (C.term i) k with
  | nor f => rfl
  | _ => simp [a,Tree.instruction] at h

theorem decode_oracle (i k : ℕ) (h : 3 ≤ opcode (E.raw c (C.term i)) k) :
    ∃ j, Matches (E.raw c (C.term i)) (E.raw c (C.term j)) k 0 ∧
      ∀ z, E.reads C i k z ↔ z.2 j = true := by
  rw [op] at h
  cases a : E.node (C.term i) k with
  | ask t =>
    have ht := E.within_node C i k
    rw [a,Tree.Within] at ht
    refine ⟨ht.choose,E.subtree c _ (by rw [node_root,ht.choose_spec,a]),fun z => ?_⟩
    rw [reads,a,Tree.holds,profile,dite_eq_left ht]
  | _ => simp [a,Tree.instruction] at h

theorem decode_test (i m : ℕ) (z : Sample) (hz : Consistent C z.2) :
    E.reads C i (port (E.raw c (C.term i)) 0 m) z ↔ C.tests i z m = true := by
  rw [reads,E.branch c _ (by simp [Tree.instruction]),node_extend,node_root,Tree.down,
    Tree.holds_fill,read_children C z hz i]
  exact E.correct _ _ (z.1,C.answers i z)

end Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
