module

public import Idempotent_Ultrafilters.LawLayoutGates

/-! # Well-foundedness of the test and directory tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External

open ForcingName Set Words
open scoped Classical

variable (F : Family)

theorem tests_founded : WellFounded (edge (code (testsMatrix F))) := by
  let r := edge (code (testsMatrix F))
  have leaf (p : Place) (h : op F p < 2) : Acc r (address p) := by
    refine .intro _ fun j e => ?_
    exact False.elim <| (not_le.mpr h) ((test_edges F p j).mp e).1
  have root (p : Place) (h : ∀ m, wire F p m = address .sink) : Acc r (address p) := by
    refine .intro _ fun j e => ?_
    obtain ⟨_,m,rfl⟩ := (test_edges F p j).mp e
    rw [h]
    exact leaf .sink (by simp [op])
  have gates (q : Tree ℕ) : ∀ k, nodeAt F k = q → Acc r (address (.gate k)) := by
    induction q with
    | zero | bit | ask =>
      intro k e
      exact leaf _ (by simp [op,e])
    | nor f ih =>
      intro k e
      refine .intro _ fun j h => ?_
      obtain ⟨_,m,rfl⟩ := (test_edges F _ j).mp h
      have a : nodeAt F (next k m) = f m := by rw [at_next,e]; rfl
      have b := ih m _ a
      rw [wire,e]
      simp only [location]
      split
      · exact root _ (fun _ => rfl)
      · exact b
  have all (p : Place) : Acc r (address p) := by
    cases p with
    | sink | label => exact leaf _ (by simp [op])
    | header | ask => exact root _ (fun _ => rfl)
    | gate k => exact gates _ k rfl
  constructor
  intro i
  refine .intro _ fun j e => (all (decode i)).inv ?_
  apply (test_edges F (decode i) j).mpr
  simpa only [edge,tests_op,tests_port] using e

noncomputable def testsTable : Program (univ : Set V) where
  matrix := testsMatrix F
  inside := mem_univ _
  founded := tests_founded F
  root := by
    change 3 ≤ opcode _ (address .header)
    rw [tests_op,decode_address]
    exact le_rfl

/-- Only the first row of the directory has dependencies, all of
which point to an inactive row. The other rows are pure data. -/
def directoryMatrix : ℕ → ℕ → ℕ
  | 0,0 => 3
  | 0,_+1 => 1
  | _+1,0 => 0
  | i+1,_+1 => address (.label i)

theorem directory_founded : WellFounded (edge (code directoryMatrix)) := by
  have inactive (i : ℕ) : Acc (edge (code directoryMatrix)) (i+1) := by
    refine .intro _ fun j e => ?_
    have a := e.1
    simp [opcode,code,directoryMatrix] at a
  constructor
  rintro (_|i)
  · refine .intro _ ?_
    rintro _ ⟨_,n,rfl⟩
    simpa [port,code,directoryMatrix] using inactive 0
  · exact inactive i

noncomputable def directoryTable : Program (univ : Set V) where
  matrix := directoryMatrix
  inside := mem_univ _
  founded := directory_founded
  root := by simp [opcode,code,directoryMatrix]

theorem directory_port (i : ℕ) :
    port directoryTable.raw (i+1) 1 = address (.label i) := by
  simp [directoryTable,Program.raw,port,code,directoryMatrix]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External
