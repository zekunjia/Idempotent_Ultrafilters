module

public import Idempotent_Ultrafilters.LambdaArithmetic

/-!
# Completeness of primitive equations for extensionally indexed symbols

A pure term can be reconstructed by applying one unary symbol to a tuple
containing all its variables. For a valid equation, the two unary functions
agree on every number, including codes whose unused tail is nonzero.
This uses extensional indexing, not an equality test for program codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.PrimEquation

open Idempotent_Ultrafilters.Higher.Lambda.Pure

private def tuple : ℕ → (ℕ → Pure) → Pure
  | 0, _ => .zero
  | n + 1, s => (s 0).pair (tuple n (fun i => s (i + 1)))

private def coord : ℕ → ℕ → ℕ
  | 0, x => x.unpair.1
  | i + 1, x => coord i x.unpair.2

private theorem coord_pr (i : ℕ) : Nat.Primrec (coord i) := by
  induction i with
  | zero => exact .left
  | succ i ih => exact ih.comp .right

private theorem project (i n : ℕ) (h : i < n) (s : ℕ → Pure) :
    PrimEquation (unary (coord_pr i) (tuple n s)) (s i) := by
  induction i generalizing n s with
  | zero =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n => exact .left _ _
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      exact (comp (coord_pr i) .right (tuple (n + 1) s)).trans
        ((unaryCongr (coord_pr i) (.right _ _)).trans
          (ih n (Nat.lt_of_succ_lt_succ h) (fun j => s (j + 1))))

private theorem factor (p : Pure) :
    ∃ f : ℕ → ℕ, ∃ hf : Nat.Primrec f,
      (∀ x, f x = p.val (fun i => coord i x)) ∧
      ∃ k : ℕ, ∀ n ≥ k, PrimEquation (unary hf (tuple n .var)) p := by
  induction p with
  | var i =>
    exact ⟨_, coord_pr i, fun _ => rfl, i + 1, fun n h => project i n h .var⟩
  | zero => exact ⟨_, .zero, fun _ => rfl, 0, fun _ _ => .zero _⟩
  | succ p ih =>
    obtain ⟨f, hf, e, k, d⟩ := ih
    exact ⟨_, Nat.Primrec.succ.comp hf, fun x => congrArg Nat.succ (e x), k,
      fun n h => (comp .succ hf _).trans ((succ _).trans (.succCongr (d n h)))⟩
  | @prim g hg p ih =>
    obtain ⟨f, hf, e, k, d⟩ := ih
    have a := Primrec.nat_iff.mp hg
    exact ⟨_, a.comp hf, fun x => congrArg g (e x), k,
      fun n h => (comp a hf _).trans (.primCongr hg (d n h))⟩
  | @bin b hb p q ih jh =>
    obtain ⟨f, hf, e, k, d⟩ := ih
    obtain ⟨g, hg, e', l, d'⟩ := jh
    have a := Primrec₂.unpaired'.mpr hb
    refine ⟨_, a.comp (hf.pair hg), ?_, max k l, ?_⟩
    · intro x
      simp only [Nat.unpaired, Nat.unpair_pair, e, e', Pure.val]
    · intro n h
      have t := (pair hf hg (tuple n .var)).trans
        (pairCongr (d n (le_trans (le_max_left _ _) h)) (d' n (le_trans (le_max_right _ _) h)))
      exact (comp a (hf.pair hg) _).trans ((unaryCongr a t).trans (binary hb p q).symm)

/-- The primitive equations derive every universally valid equality of pure terms. -/
theorem complete {p q : Pure} (e : ∀ x, p.val x = q.val x) : PrimEquation p q := by
  obtain ⟨f, hf, a, k, d⟩ := factor p
  obtain ⟨g, hg, b, l, c⟩ := factor q
  have eq : f = g := funext fun x => (a x).trans ((e _).trans (b x).symm)
  subst g
  exact (d (max k l) (le_max_left _ _)).symm.trans (c (max k l) (le_max_right _ _))

end Idempotent_Ultrafilters.Higher.Lambda.PrimEquation
