module

public import Idempotent_Ultrafilters.LawGroundWalk

/-! # Unfolding Borel gates without any choice of test codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

variable (P : Program N)

noncomputable def layer (x : ℕ) (prev : ∀ y, edge P.raw y x → Tree ℕ) : Tree ℕ :=
  if opcode P.raw x = 0 then .zero
  else if opcode P.raw x = 1 then .bit (numbers.symm (port P.raw x 0))
  else if a : opcode P.raw x = 2 then .nor fun n => prev _ ⟨a.ge,n,rfl⟩
  else .ask (x/2)

noncomputable def expand : ℕ → Tree ℕ := P.founded.fix (C := fun _ => Tree ℕ) (layer P)

theorem expand_eq (x : ℕ) : expand P x =
    if opcode P.raw x = 0 then .zero
    else if opcode P.raw x = 1 then .bit (numbers.symm (port P.raw x 0))
    else if opcode P.raw x = 2 then .nor fun n => expand P (port P.raw x n)
    else .ask (x/2) := by
  conv => lhs; rw [expand,WellFounded.fix_eq,layer]
  by_cases e : opcode P.raw x = 2 <;> simp [e,expand]

theorem expand_correct (z : Law.Sample) (x : ℕ) :
    (expand P x).holds z.1 z.2 ↔ P.reads (spread z) x := by
  induction x using P.founded.induction with
  | h x ih =>
    rw [expand_eq,Program.reads_eq]
    split
    · rfl
    split
    · rfl
    split
    · rename_i e
      exact not_congr (exists_congr fun n => ih _ ⟨e.ge,n,rfl⟩)
    · rfl

noncomputable def down (a n : ℕ) :=
  if a = 0 then 0 else if opcode P.raw (a-1) = 2 then port P.raw (a-1) n + 1 else 0

noncomputable def gateTree (a : ℕ) : Tree ℕ := if a = 0 then .zero else expand P (a-1)

theorem step (a n : ℕ) : descend (gateTree P a) n = gateTree P (down P a n) := by
  cases a with
  | zero => simp [gateTree,down,descend]
  | succ a =>
    simp only [down,gateTree,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [expand_eq]
    split_ifs <;> first | rfl | simp_all

theorem walk_eq (a : ℕ) (l : List ℕ) :
    walk (gateTree P a) l = gateTree P (run (down P) a l) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [walk,run,ih,step]

theorem down_binary (h : TransitiveZF N) : Binary N (down P) := by
  intro k u v a b
  have g := Term.param (n := k) P.inside
  have r := back_term h a
  exact branch (eq_term h a 0) (constant h 0)
    (branch (eq_term h (opcode_term h g r) 2) ((port_term h g r b).succ h) (constant h 0))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
