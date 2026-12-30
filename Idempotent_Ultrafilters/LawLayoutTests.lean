module

public import Idempotent_Ultrafilters.LawLayoutTables

/-! # Exact test semantics on unrestricted masks and answer streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External

open ForcingName Set Words
open scoped Classical

variable (F : Family) (z : Law.Sample)

def spread : Law.Sample := (z.1,fun j => z.2 (j / 2))

theorem tests_raw : (testsTable F).raw = code (testsMatrix F) := rfl

theorem reads_at (p : Place) :
    (testsTable F).reads (spread z) (address p) ↔
      if op F p = 0 then False
      else if op F p = 1 then z.1 (numbers.symm (wire F p 0)) = true
      else if op F p = 2 then ¬∃ n, (testsTable F).reads (spread z) (wire F p n)
      else z.2 (address p / 2) = true := by
  rw [Program.reads_eq]
  simp only [tests_raw,tests_op,tests_port,decode_address,spread]

theorem reads_node (q : Tree ℕ) : ∀ k, nodeAt F k = q →
    ((testsTable F).reads (spread z) (address (location F k)) ↔ q.holds z.1 z.2) := by
  induction q with
  | zero =>
    intro k e
    simp only [location,e,reads_at,op,Tree.holds,ite_true]
  | bit w =>
    intro k e
    simp only [location,e,reads_at,op,wire,Tree.holds,Equiv.symm_apply_apply,
      one_ne_zero,ite_false,ite_true]
  | ask n =>
    intro k e
    have a : (2*n+1) / 2 = n := by omega
    simp only [location,e,reads_at]
    simp [op,Tree.holds,address,a]
  | nor f ih =>
    intro k e
    simp only [location,e]
    rw [reads_at,Tree.holds]
    simp only [op,e,wire,show (2 : ℕ) ≠ 0 by decide,show (2 : ℕ) ≠ 1 by decide,
      ite_false,ite_true]
    apply not_congr
    apply exists_congr
    intro n
    exact ih n (next k n) (by rw [at_next,e]; rfl)

/-- The directory selects the test of the node, and its metadata
selects the root of the Boolean test at the indicated point. -/
theorem reads_test (i m : ℕ) :
    (testsTable F).test (port directoryTable.raw (i+1) 1) (spread z,m) = true ↔
      (F i m).holds z.1 z.2 := by
  simp only [Program.test,directory_port,tests_raw,tests_port,decode_address,wire,
    decide_eq_true_eq]
  exact reads_node F z _ _ (at_start F i m)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External
