module

public import Idempotent_Ultrafilters.LawGroundTables

/-! # Exact reconstruction from internal path and Borel codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

/-- Each occurrence has its own code; no extensional selector on Borel
functions is assumed. The condition on a missing path is vacuous. -/
structure Coded (N : Set V) (t : Law.Term) (f : External.Family) : Prop where
  shape : domain t ∈ reals N
  tests : labels f ∈ N
  correct : ∀ i s, entry t i = some s → ∀ m (z : Law.Sample),
    (f i m).holds z.1 z.2 ↔ s.test (z,m) = true

variable {t : Law.Term} (h : TransitiveZF N) (c : Coded N t F)

noncomputable abbrev compile (h : TransitiveZF N) (c : Coded N t F) :=
  layout h c.shape c.tests

theorem alive_iff (r : ℕ) : (compile h c).live r ↔ (entry t r).isSome = true := by
  change 3 ≤ opcode (code (shapeMatrix t)) r ↔ _
  rw [shape_op]
  cases entry t r <;> simp

theorem read_test {r : ℕ} {s : Law.Term} (p : entry t r = some s) :
    (compile h c).test r = s.test := by
  funext ⟨z,m⟩
  apply Bool.eq_iff_iff.mpr
  exact (reads_test F z r m).trans (c.correct _ _ p m z)

theorem decode_tree (s : Law.Term) :
    ∀ r, entry t r = some s → (compile h c).tree r = s := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro r p
    have ext {x y : Law.Term} (e : x.test = y.test) (a : x.child = y.child) : x = y := by
      cases x; cases y
      simp only [Law.Term.test] at e
      simp only [Law.Term.child] at a
      cases e; cases a; rfl
    apply ext ((root _ _).trans (read_test h c p))
    funext n
    have b : (compile h c).live r := (alive_iff h c r).mpr (by rw [p]; rfl)
    have e : (compile h c).target r n = Encoding.extend r n := shape_port t r n
    rw [child _ b,e]
    have d := entry_next t p n
    cases a : s.child n with
    | none => simp [alive_iff,d,a]
    | some u => simp [alive_iff,d,a,ih u (Law.Term.child_lt a) _ (d.trans a)]

theorem exact_root : (compile h c).live 0 ∧ (compile h c).tree 0 = t :=
  ⟨(compile h c).shape.root,decode_tree h c t _ (entry_root t)⟩

include h c in
theorem covered : t ∈ System.LiteralTerms N :=
  (exact_root h c).2 ▸ System.layout_mem h _ (exact_root h c).1

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
