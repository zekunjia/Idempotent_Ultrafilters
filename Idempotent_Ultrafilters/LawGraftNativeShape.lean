module

public import Idempotent_Ultrafilters.LawGraftTree

/-! # From native query trees to explicit shape tables

Even addresses carry the original nodes. The arrow to address 1
represents absence. Reachability is recomputed from the original
table inside the ground model, before the new table is formed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512

namespace Native

variable {W : Set V} {k : ℕ} {p : Env k → Program N}

theorem twice_half (i : ℕ) : twice i / 2 = i := by unfold twice; omega
theorem odd_half (i : ℕ) : (twice i + 1) / 2 = i := by unfold twice; omega

theorem even_def (h : TransitiveZF W) {i : Env k → ℕ} (a : Number W i) :
    Definable W fun v => i v = twice (i v/2) :=
  (a.eq (twice_term h (half_term h a))).congr fun _ _ => nat_inj.eq_iff

variable (P : Program N)

noncomputable def shape (i c : ℕ) :=
  if i = twice (i/2) then
    if c = 0 then 3 else if P.below (i/2) (c-1) then twice (c-1) else 1
  else 0

theorem shape_term (h : TransitiveZF W) (t : Term W fun v => (p v).raw) :
    Term W fun v => code (shape (p v)) := by
  apply Term.graph_by h
  apply Term.graph_by h
  have i := ((first W k).num h).lift
  have c := (first W (k+1)).num h
  have b := back_term h c
  have q := Program.below_def (P := fun v => p (drop (drop v))) h t.weaken.weaken (half_term h i) b
  exact branch (even_def h i) (branch (eq_term h c 0) (constant h 3)
    (branch q (twice_term h b) (constant h 1))) (constant h 0)

theorem even_op (i : ℕ) : opcode (code (shape P)) (twice i) = 3 := by
  simp [opcode,code,shape,twice_half]

theorem odd_op (i : ℕ) : opcode (code (shape P)) (twice i + 1) = 0 := by
  simp [opcode,code,shape,odd_half]

theorem even_port (i n : ℕ) : port (code (shape P)) (twice i) n =
    if P.below i n then twice n else 1 := by
  simp [port,code,shape,twice_half]

theorem shape_founded : WellFounded (edge (code (shape P))) := by
  let r := edge (code (shape P))
  have odd (i : ℕ) : Acc r (twice i+1) := by
    refine .intro _ fun _ a => ?_
    have b := a.1
    rw [odd_op] at b
    omega
  have even (i : ℕ) : Acc r (twice i) := by
    induction i using P.founded.transGen.induction with
    | h i ih =>
      refine .intro _ ?_
      rintro _ ⟨_,m,rfl⟩
      rw [even_port]
      split
      · rename_i b
        exact ih _ b.1
      · exact odd 0
  constructor
  intro i
  have e : i = twice (i/2) ∨ i = twice (i/2)+1 := by unfold twice; omega
  exact e.elim (fun b => b.symm ▸ even (i/2)) (fun b => b.symm ▸ odd (i/2))

noncomputable def shapeTable (h : TransitiveZF N) : Program N where
  matrix := shape P
  inside := (shape_term (p := fun _ : Env 0 => P) h (Term.param P.inside)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  founded := shape_founded P
  root := (even_op P 0).ge

end Native

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
