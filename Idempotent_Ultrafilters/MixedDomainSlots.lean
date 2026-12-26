module

public import Idempotent_Ultrafilters.MixedDomainRel
public import Idempotent_Ultrafilters.BasisStructure

/-! # Number terms and real slots over a countable presentation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

variable {n r k : ℕ} {S W : Family}

theorem numeral (i : ℕ) : Numeric (fun _ : Tuple n r => i) := by
  induction i with
  | zero => exact Numeric.zero
  | succ i ih => exact ih.add (Q := fun _ => 1) ⟨.one,fun _ => rfl⟩

variable {i j : Tuple n r → ℕ}

theorem upNum (hi : Numeric i) : Numeric fun v : Tuple (n+1) r => i (restNat v) := by
  obtain ⟨t,e⟩ := hi
  exact ⟨t.liftBy Fin.succ, fun v => (e _).trans (t.lift_eval Fin.succ v.1).symm⟩

theorem upSet (hi : Numeric i) : Numeric fun v : Tuple n (r+1) => i (restSet v) := by
  obtain ⟨t,e⟩ := hi
  exact ⟨t,fun v => e (restSet v)⟩

theorem same (hi : Numeric i) (hj : Numeric j) : Rel S W fun v => i v = j v := by
  obtain ⟨t,e⟩ := hi
  obtain ⟨u,f⟩ := hj
  apply (Rel.basic (.atom (.eq t u))).congr
  intro v _
  rw [e,f]
  rfl

inductive Slot (S : Family) : (Tuple n r → Set ℕ) → Prop
  | var (i : Fin r) : Slot S fun v => v.2 i
  | param {X : Set ℕ} (m : X ∈ S) : Slot S fun _ => X

variable {X : Tuple n r → Set ℕ}

theorem Slot.number (h : Slot S X) : Slot S fun v : Tuple (n+1) r => X (restNat v) := by
  cases h with
  | var a => exact .var a
  | param m => exact .param m

theorem Slot.set (h : Slot S X) : Slot S fun v : Tuple n (r+1) => X (restSet v) := by
  cases h with
  | var a => exact .var a.succ
  | param m => exact .param m

theorem Slot.query (h : Slot S X) : Rel S W fun v => X v ∈ W := by
  cases h with
  | var a => exact Rel.basic (.query a)
  | @param A m =>
    refine ⟨1,fun _ => A,fun _ => m,.query (Fin.natAdd r 0),fun v _ => ?_⟩
    simp only [Mixed.Formula.evalOn,Fin.append_right]

theorem Slot.digit (h : Slot S X) (hi : Numeric i) : Rel S W fun v => i v ∈ X v := by
  obtain ⟨t,e⟩ := hi
  cases h with
  | var a =>
    apply (Rel.basic (.atom (.mem t a))).congr
    intro v _
    rw [e]
    rfl
  | @param A m =>
    refine ⟨1,fun _ => A,fun _ => m,.atom (.mem t (Fin.natAdd r 0)),fun v _ => ?_⟩
    simp only [Mixed.Formula.evalOn,Mixed.Atom.eval,Fin.append_right,e]

theorem edge {d : Set ℕ} (m : d ∈ S) (hi : Numeric i) (hj : Numeric j) :
    Rel S W fun v => BasisStructure.edge d (i v) (j v) :=
  (Slot.param m).digit (((hi.add hj).mul (hi.add hj)).add hi)

end Idempotent_Ultrafilters.Universe.MixedDomain
