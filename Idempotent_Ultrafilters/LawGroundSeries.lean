module

public import Idempotent_Ultrafilters.LawGroundEquivalence

/-! # Closure of internally path-coded terms under adjoining a new test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

/-- Index 0 supplies an arbitrary root test (its child slots are ignored).
Index n+1 supplies the term at slot n if n belongs to the specified domain.
A missing slot can therefore be padded with any fixed term. -/
structure Series (N : Set V) (t : ℕ → Law.Term) (f : ℕ → External.Family) : Prop where
  each : ∀ n, Coded N (t n) (f n)
  paths : omegaGraph (fun n => real (domain (t n))) ∈ N
  values : omegaGraph (fun n => labels (f n)) ∈ N

variable {t : ℕ → Law.Term} {f : ℕ → External.Family}
  (h : TransitiveZF N) (c : Series N t f)

noncomputable def slots (D : Set ℕ) (i : ℕ) := if i = 0 then 0 else if i-1 ∈ D then 1 else 0

theorem internal_sequence {D : Set ℕ} (d : D ∈ reals N) :
    Graft.Coded N (fun n => compile h (c.each n)) (slots D) := by
  have a := ((first N 0).num h).lift.lift
  have b := ((first N 1).num h).lift
  have u := (first N 2).num h
  constructor
  · apply omegaGraph_of_term h
    apply Term.graph_by h
    apply Term.graph_by h
    exact shape_num h (t := fun v => t (num (drop (drop v) 0))) (Graft.array h c.paths a) b u
  · apply omegaGraph_of_term h
    apply Term.graph_by h
    apply Term.graph_by h
    exact matrix_num h (f := fun v => f (num (drop (drop v) 0))) (Graft.array h c.values a) b u
  · exact omegaGraph_of_term h (Term.param (compile h (c.each 0)).directory.inside)
  · apply omegaGraph_of_term h
    have i := (first N 0).num h
    have q : Definable N fun v : Env 1 => num (v 0)-1 ∈ D :=
      ((back_term h i).mem (Term.param (mem_reals.mp d))).congr fun _ _ => mem_real
    exact branch (eq_term h i 0) (constant h 0) (branch q (constant h 1) (constant h 0))
  · intro n e
    simp [slots] at e
    simp only [slots,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left e]
    exact (exact_root h (c.each _)).1

include h c in
theorem adjoin {D : Set ℕ} (d : D ∈ reals N) :
    ∃ u : Law.Term, (∃ g, Coded N u g) ∧ u.test = (t 0).test ∧
      ∀ n, u.child n = if n ∈ D then some (t (n+1)) else none := by
  obtain ⟨L,e,b⟩ := Graft.exists_layout h _ _ (internal_sequence h c d)
  refine ⟨L.tree 0,(literal_iff_coded h _).mp (System.layout_mem h L L.shape.root),?_,?_⟩
  · rw [e,show slots D 0 = 0 by simp [slots],← root,(exact_root h (c.each 0)).2]
  intro n
  rw [b]
  by_cases a : n ∈ D
  · simp [slots,a,(exact_root h (c.each (n+1))).2]
  · simp [slots,a]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
