module

public import Idempotent_Ultrafilters.NormalForm
public import Idempotent_Ultrafilters.CategoryNarrow

/-!
# Formulas without oracle atoms

Evaluating an array at the principal ultrafilter at zero turns each
continuous query into a finite test. Conversely, evaluating its numerical
term at the coordinate zero eliminates the oracle altogether. Thus one
formula at each height suffices for all cylinder constructions of that
height, with a parameter for the individual construction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Primary

def Formula.NoOracle : Formula → Prop
  | .equal _ _ => True
  | .ask _ => False
  | .neg f | .ex f => f.NoOracle
  | .conj f g => f.NoOracle ∧ g.NoOracle

theorem Formula.NoOracle.change {f : Formula} (h : f.NoOracle)
    (U V : Ultrafilter ℕ) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    f.eval U x B v ↔ f.eval V x B v := by
  induction f generalizing v with
  | equal => rfl
  | ask => exact False.elim h
  | neg f ih => exact not_congr (ih h _)
  | conj f g ih jh => exact and_congr (ih h.1 _) (jh h.2 _)
  | ex f ih => exact exists_congr fun _ => ih h _

private theorem principal_layer {D : Set ℕ → Prop} {r : ℕ}
    (h : Red (pure 0) r D) : Cantor.Layer Cantor.FiniteTest r {x | D x} := by
  induction h with
  | query F hf => exact .base (hf 0)
  | sup _ _ ih => exact .sup ih
  | inf _ _ ih => exact .inf ih

theorem Formula.NoOracle.finite_layer {f : Formula} (h : f.NoOracle)
    (U : Ultrafilter ℕ) (B : ℕ → ℕ) (v : List ℕ) :
    Cantor.Layer Cantor.FiniteTest f.quantifiers.length {x | f.eval U (bits x) B v} := by
  obtain ⟨F, hf, he⟩ := f.normalize B v
  have eq : (fun x => f.eval U (bits x) B v) =
      fun x => QEval f.quantifiers (fun w => support (F w (bits x)) ∈ (pure 0 : Ultrafilter ℕ)) :=
    funext fun x => propext ((h.change U (pure 0) _ _ _).trans (he _ _))
  apply principal_layer
  rw [eq]
  exact qEval_red _ _ _ fun w => reads_of_continuous (hf w)

theorem Formula.NoOracle.cylinder_layer {f : Formula} (h : f.NoOracle)
    (U : Ultrafilter ℕ) (B : ℕ → ℕ) (v : List ℕ) :
    Cantor.Layer Cantor.Cylinder (f.quantifiers.length + 1) {x | f.eval U (bits x) B v} :=
  (h.finite_layer U B v).shift fun _ hf => hf.layer_one

/-- Evaluate at the single coordinate zero with no oracle. Both variables bound
inside the recursion step are zero; the first is skipped. -/
def Term.atZero (t : Term) : Term := .iter .zero (t.rename Nat.succ) (.succ .zero)

theorem Term.eval_atZero (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    t.atZero.eval x B v = t.eval x B (0 :: v) :=
  t.eval_rename x B (show Embeds Nat.succ (0 :: v) (0 :: 0 :: v) from fun _ => rfl)

def tests (qs : List Bool) : Formula :=
  Formula.quantify qs (.equal (Term.lookup qs.length).atZero .zero)

theorem tests_noOracle (qs : List Bool) : (tests qs).NoOracle := by
  have aux (f : Formula) (hf : f.NoOracle) : (Formula.quantify qs f).NoOracle := by
    induction qs with
    | nil => exact hf
    | cons b qs ih => cases b <;> exact ih
  exact aux _ trivial

theorem tests_eval (qs : List Bool) (U : Ultrafilter ℕ) (x : ℕ → Bool) (B : ℕ → ℕ) :
    (tests qs).eval U x B [] ↔ (template qs).eval (pure 0) x B [] := by
  rw [tests, template, Formula.eval_quantify, Formula.eval_quantify]
  apply QEval.congr
  intro v
  rw [Formula.eval, Term.eval_atZero, Term.eval, Formula.eval]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

/-- One formula with no number parameters and no oracle atoms handles all
constructions at the given height. -/
theorem tests_layer {D : Cantor.Family} {r : ℕ}
    (h : Cantor.Layer Cantor.FiniteTest r D) :
    ∃ B : ℕ → ℕ, ∀ U x, x ∈ D ↔ (tests (pairedPrefix r)).eval U (bits x) B [] := by
  have hr : Red (pure 0) r (· ∈ D) := by
    induction h with
    | base h => exact h.query _
    | sup _ ih => exact .sup _ ih
    | inf _ ih => exact .inf _ ih
  obtain ⟨F, hf, he⟩ := hr.uniform
  obtain ⟨B, hB⟩ := template_represents (pairedPrefix r)
    (fun v x => bits (F v (support x))) (fun v => (hf v).continuous)
  refine ⟨B, ?_⟩
  intro U x
  rw [tests_eval, hB]
  simpa only [support_bits] using he x

theorem tests_cylinders {D : Cantor.Family} {r : ℕ}
    (h : Cantor.Layer Cantor.Cylinder r D) :
    ∃ B : ℕ → ℕ, ∀ U x, x ∈ D ↔ (tests (pairedPrefix r)).eval U (bits x) B [] :=
  tests_layer (h.relax fun _ ht => ht.finiteTest)

theorem arithmetic_iff_noOracle (D : Cantor.Family) :
    Cantor.Arithmetic D ↔
      ∃ (f : Formula) (B : ℕ → ℕ), f.NoOracle ∧ ∀ U x, x ∈ D ↔ f.eval U (bits x) B [] := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨B, he⟩ := tests_layer hr
    exact ⟨_, B, tests_noOracle _, he⟩
  · rintro ⟨f, B, hf, he⟩
    have eq : D = {x | f.eval (pure 0) (bits x) B []} := Set.ext (he _)
    rw [eq]
    exact ⟨_, hf.finite_layer _ _ _⟩

end Primary

end Idempotent_Ultrafilters
