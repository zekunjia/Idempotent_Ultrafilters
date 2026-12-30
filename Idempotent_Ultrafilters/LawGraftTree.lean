module

public import Idempotent_Ultrafilters.LawGraftBank

/-! # Adjoining an arbitrary new test to an internal sequence of trees

The construction only uses the four input graphs in the ground
model. Tests agree on all arguments, not only on profiles satisfying
an equation. Missing and repeated children keep their original slots.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512


def directory (i c : ℕ) :=
  if i = 0 then (if c = 0 then 3 else 1) else if c = 0 then 0 else row (i-1) 0

theorem dir_mem (h : TransitiveZF N) : code directory ∈ N := by
  suffices Term N (fun _ : Env 0 => code directory) from
    this.closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Term.graph_by h
  apply Term.graph_by h
  have x := ((first N 0).num h).lift
  have y := (first N 1).num h
  exact branch (eq_term h x 0) (branch (eq_term h y 0) (constant h 3) (constant h 1))
    (branch (eq_term h y 0) (constant h 0) (row_term h (back_term h x) (constant h 0)))

theorem dir_founded : WellFounded (edge (code directory)) := by
  have inactive (i : ℕ) : Acc (edge (code directory)) (i+1) := by
    refine .intro _ fun _ e => ?_
    have a := e.1
    simp [opcode,code,directory] at a
  constructor
  rintro (_|i)
  · refine .intro _ ?_
    rintro _ ⟨_,m,rfl⟩
    simpa [port,code,directory] using inactive 0
  · exact inactive i

variable (h : TransitiveZF N) (a : Coded N U j)

noncomputable def graft : Layout N :=
  ⟨shapeTable U j h a,bank h a,⟨directory,dir_mem h,dir_founded,by simp [opcode,code,directory]⟩⟩

theorem exact_test (i : ℕ) : (graft h a).test i = (U (block i)).test (index j i) := by
  funext ⟨z,m⟩
  have e : port (graft h a).directory.raw (i+1) 1 = row i 0 := by
    change port (code directory) (i+1) 1 = _
    simp [port,code,directory]
  rw [Layout.test,e]
  exact bank_test h a i z m

theorem live_pos (n i : ℕ) :
    (graft h a).live (pos n i) ↔ (U (n+1)).live i := by
  unfold live
  change 3 ≤ opcode (code (shape U j)) _ ↔ _
  rw [pos_op]

theorem target_pos (n i m : ℕ) :
    (graft h a).target (pos n i) m = pos n ((U (n+1)).target i m) :=
  pos_port U j n i m

theorem term_eq {s t : Law.Term} (b : s.test = t.test) (c : s.child = t.child) : s = t := by
  cases s
  cases t
  simp only [Law.Term.test] at b
  simp only [Law.Term.child] at c
  cases b
  cases c
  rfl

theorem subtree (n i : ℕ) (live : (U (n+1)).live i) :
    (graft h a).tree (pos n i) = (U (n+1)).tree i := by
  induction i using (U (n+1)).shape.founded.induction with
  | h i ih =>
    apply term_eq
    · rw [root,root,exact_test,block_pos,index_pos]
    funext m
    rw [child _ ((live_pos h a n i).mpr live),child _ live,target_pos]
    by_cases q : (U (n+1)).live ((U (n+1)).target i m)
    · rw [ite_eq_left ((live_pos h a n _).mpr q),ite_eq_left q]
      exact congrArg some (ih _ ⟨le_trans (by decide : 2 ≤ 3) live,m,rfl⟩ q)
    · rw [ite_eq_right (mt (live_pos h a n _).mp q),ite_eq_right q]

theorem graft_child (n : ℕ) : ((graft h a).tree 0).child n =
    if j (n+1) = 0 then none else some ((U (n+1)).tree (j (n+1)-1)) := by
  have live : (graft h a).live 0 := (graft h a).shape.root
  have e : (graft h a).target 0 n = jump j n := first_port U j n
  rw [child _ live,e,jump]
  split
  · have dead : ¬(graft h a).live 1 := by
      change ¬3 ≤ opcode (code (shape U j)) 1
      simp [opcode,code,shape]
    rw [ite_eq_right dead]
  · rename_i b
    rw [ite_eq_left ((live_pos h a n _).mpr (a.live n b)),subtree h a n _ (a.live n b)]

theorem exists_layout (h : TransitiveZF N) (U : ℕ → Layout N) (j : ℕ → ℕ) (a : Coded N U j) :
    ∃ L : Layout N, (L.tree 0).test = (U 0).test (j 0) ∧
    ∀ n, (L.tree 0).child n =
      if j (n+1) = 0 then none else some ((U (n+1)).tree (j (n+1)-1)) :=
  ⟨graft h a,((graft h a).root 0).trans (exact_test h a 0),graft_child h a⟩

theorem literal (h : TransitiveZF N) (a : Coded N U j) :
    (graft h a).tree 0 ∈ System.LiteralTerms N :=
  System.layout_mem h _ (graft h a).shape.root

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
