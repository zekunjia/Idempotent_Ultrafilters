module

public import Idempotent_Ultrafilters.LawLiteralMain

/-! # Internal shape table for grafting a countable family of trees

Slot zero in the input array supplies the root test; its index is
unshifted. The remaining indices are shifted by one, reserving zero
for an absent child. Addresses one and zero in the new shape table
are respectively a dead node and the new root.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512


structure Coded (N : Set V) (U : ℕ → Layout N) (j : ℕ → ℕ) : Prop where
  shape : omegaGraph (fun n => (U n).shape.raw) ∈ N
  tests : omegaGraph (fun n => (U n).tests.raw) ∈ N
  directory : omegaGraph (fun n => (U n).directory.raw) ∈ N
  offsets : omegaGraph (fun n => nat (j n)) ∈ N
  live : ∀ n, j (n+1) ≠ 0 → (U (n+1)).live (j (n+1)-1)

def pos (n i : ℕ) := Nat.pair n i + 2

def block (i : ℕ) := if i = 0 then 0 else (i-2).unpair.1 + 1

def index (j : ℕ → ℕ) (i : ℕ) := if i = 0 then j 0 else (i-2).unpair.2

theorem block_pos (n i : ℕ) : block (pos n i) = n+1 := by simp [block,pos]

theorem index_pos (n i : ℕ) : index j (pos n i) = i := by simp [index,pos]

theorem array {k : ℕ} (h : TransitiveZF N) {u : ℕ → V} (m : omegaGraph u ∈ N)
    {i : Env k → ℕ} (x : Number N i) :
    Term N fun v => u (i v) := by
  simpa only [readAt_graph] using (Term.param m).readAt x h

theorem offset {k : ℕ} (h : TransitiveZF N) (a : Coded N U j)
    {i : Env k → ℕ} (x : Number N i) : Number N fun v => j (i v) :=
  array h a.offsets x

theorem two_back {k : ℕ} (h : TransitiveZF N) {i : Env k → ℕ} (x : Number N i) :
    Number N fun v => i v - 2 := by
  simpa only [Nat.sub_sub] using back_term h (back_term h x)

theorem block_term {k : ℕ} (h : TransitiveZF N) {i : Env k → ℕ} (x : Number N i) :
    Number N fun v => block (i v) :=
  branch (eq_term h x 0) (constant h 0) (((split_term h (two_back h x)).1).succ h)

theorem index_term {k : ℕ} (h : TransitiveZF N) (a : Coded N U j)
    {i : Env k → ℕ} (x : Number N i) : Number N fun v => index j (i v) :=
  branch (eq_term h x 0) (offset h a (constant h 0)) (split_term h (two_back h x)).2

theorem pos_term {k : ℕ} (h : TransitiveZF N) {i l : Env k → ℕ}
    (x : Number N i) (y : Number N l) : Number N fun v => pos (i v) (l v) :=
  ((pair_term h x y).succ h).succ h

section

variable (U j)

def jump (n : ℕ) := if j (n+1) = 0 then 1 else pos n (j (n+1)-1)

noncomputable def shape (i c : ℕ) :=
  if i = 0 then (if c = 0 then 3 else jump j (c-1))
  else if i = 1 then 0
  else if c = 0 then opcode (U (block i)).shape.raw (index j i)
  else pos (i-2).unpair.1 ((U (block i)).target (index j i) (c-1))

theorem shape_mem (h : TransitiveZF N) (a : Coded N U j) : code (shape U j) ∈ N := by
  suffices Term N (fun _ : Env 0 => code (shape U j)) from
    this.closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Term.graph_by h
  apply Term.graph_by h
  have x := ((first N 0).num h).lift
  have y := (first N 1).num h
  have b := back_term h y
  have r := offset h a (b.succ h)
  have t := array h a.shape (block_term h x)
  have i := index_term h a x
  exact branch (eq_term h x 0) (branch (eq_term h y 0) (constant h 3)
    (branch (eq_term h r 0) (constant h 1) (pos_term h b (back_term h r))))
    (branch (eq_term h x 1) (constant h 0) (branch (eq_term h y 0)
      (opcode_term h t i) (pos_term h (split_term h (two_back h x)).1 (port_term h t i b))))

theorem first_port (n : ℕ) : port (code (shape U j)) 0 n = jump j n := by
  simp [port,code,shape]

theorem pos_op (n i : ℕ) :
    opcode (code (shape U j)) (pos n i) = opcode (U (n+1)).shape.raw i := by
  simp [opcode,code,shape,block,index,pos]

theorem pos_port (n i m : ℕ) :
    port (code (shape U j)) (pos n i) m = pos n ((U (n+1)).target i m) := by
  simp [port,code,shape,block,index,pos]

theorem shape_founded : WellFounded (edge (code (shape U j))) := by
  let r := edge (code (shape U j))
  have p (n i : ℕ) : Acc r (pos n i) := by
    induction i using (U (n+1)).shape.founded.induction with
    | h i ih =>
      refine .intro _ ?_
      rintro _ ⟨b,m,rfl⟩
      rw [pos_op] at b
      rw [pos_port]
      exact ih _ ⟨b,m,rfl⟩
  have tail (i : ℕ) : Acc r (i+1) := by
    cases i with
    | zero =>
      refine .intro _ fun _ e => ?_
      have x := e.1
      simp [opcode,code,shape] at x
    | succ i => simpa only [pos,Nat.pair_unpair] using p i.unpair.1 i.unpair.2
  constructor
  rintro (_|i)
  · refine .intro _ ?_
    rintro _ ⟨_,n,rfl⟩
    rw [first_port,jump]
    split
    · exact tail 0
    · exact p _ _
  · exact tail i

noncomputable def shapeTable (h : TransitiveZF N) (a : Coded N U j) : Program N :=
  ⟨shape U j,shape_mem U j h a,shape_founded U j,by simp [opcode,code,shape]⟩

end

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
