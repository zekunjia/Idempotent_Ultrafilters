module

public import Idempotent_Ultrafilters.LawGraftNativeShape

/-! # Reindexing query gates without changing their inputs

Odd rows hold test metadata, even for a test whose address happens
to be a bit gate. On the even rows the operand of a bit gate is never
doubled, since that operand is a mask coordinate, not a gate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512

namespace Native

variable {W : Set V} {k : ℕ} {p : Env k → Program N}

variable (P : Program N)

noncomputable def tests (i c : ℕ) :=
  let op := opcode P.raw (i/2)
  let q := port P.raw (i/2) (c-1)
  if i = twice (i/2) then
    if c = 0 then op else if op = 1 then q else twice q
  else if c = 0 then 0 else twice q

theorem tests_term (h : TransitiveZF W) (t : Term W fun v => (p v).raw) :
    Term W fun v => code (tests (p v)) := by
  apply Term.graph_by h
  apply Term.graph_by h
  have i := ((first W k).num h).lift
  have c := (first W (k+1)).num h
  have o := opcode_term h t.weaken.weaken (half_term h i)
  have q := port_term h t.weaken.weaken (half_term h i) (back_term h c)
  exact branch (even_def h i)
    (branch (eq_term h c 0) o (branch (eq_term h o 1) q (twice_term h q)))
    (branch (eq_term h c 0) (constant h 0) (twice_term h q))

theorem tests_even (i : ℕ) : opcode (code (tests P)) (twice i) = opcode P.raw i := by
  simp [opcode,code,tests,twice_half]

theorem tests_odd (i : ℕ) : opcode (code (tests P)) (twice i + 1) = 0 := by
  simp [opcode,code,tests,odd_half]

theorem tests_port (i n : ℕ) : port (code (tests P)) (twice i) n =
    if opcode P.raw i = 1 then port P.raw i n else twice (port P.raw i n) := by
  simp [port,code,tests,twice_half]

theorem tests_metadata (i n : ℕ) : port (code (tests P)) (twice i + 1) n =
    twice (port P.raw i n) := by
  simp [port,code,tests,odd_half]

theorem tests_founded : WellFounded (edge (code (tests P))) := by
  let r := edge (code (tests P))
  have odd (i : ℕ) : Acc r (twice i+1) := by
    refine .intro _ fun _ a => ?_
    have b := a.1
    rw [tests_odd] at b
    omega
  have even (i : ℕ) : Acc r (twice i) := by
    induction i using P.founded.induction with
    | h i ih =>
      refine .intro _ ?_
      rintro _ ⟨op,m,rfl⟩
      rw [tests_even] at op
      rw [tests_port,ite_eq_right (by omega)]
      exact ih _ ⟨op,m,rfl⟩
  constructor
  intro i
  have e : i = twice (i/2) ∨ i = twice (i/2)+1 := by unfold twice; omega
  exact e.elim (fun b => b.symm ▸ even (i/2)) (fun b => b.symm ▸ odd (i/2))

noncomputable def bank (h : TransitiveZF N) : Program N where
  matrix := tests P
  inside := (tests_term (p := fun _ : Env 0 => P) h (Term.param P.inside)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  founded := tests_founded P
  root := by rw [show 0 = twice 0 from rfl,tests_even]; exact P.root

theorem reads (h : TransitiveZF N) (z : Law.Sample) (i : ℕ) :
    (bank P h).reads (z.1,fun k => z.2 (k/2)) (twice i) ↔ P.reads z i := by
  have raw : (bank P h).raw = code (tests P) := rfl
  induction i using P.founded.induction with
  | h i ih =>
    rw [Program.reads_eq,Program.reads_eq P,raw,tests_even]
    simp only [twice_half]
    by_cases e : opcode P.raw i = 2
    · simp only [e,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,ite_false,ite_true]
      apply not_congr
      apply exists_congr
      intro m
      rw [tests_port,ite_eq_right (by omega)]
      exact ih _ ⟨e.ge,m,rfl⟩
    · by_cases b : opcode P.raw i = 1
      · simp [b,tests_port]
      · simp [e,b]

end Native

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
