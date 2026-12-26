module

public import Idempotent_Ultrafilters.ProjectiveTransfer

/-!
# Invariant systems over subcubes

One coordinate owns each equation. On admissible sets of coordinates both
the action and all active equations commute with restriction. This suffices
to propagate invariance and recurrence at a directed union, even when the
union is itself only an intermediate stage of the construction.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Idempotent_Ultrafilters.Law.Cube

abbrev Distribution {V : Type*} (A : Set V) := ProbabilityMeasure (A → Bool)

variable {V E γ ι : Type*} {K : ι → Set V} {μ : ∀ i, Distribution (K i)}
    {A B C : Set V}

/-- The law on the larger coordinate set extends the one on the smaller. -/
def Preserves (h : A ⊆ B) (p : Distribution A) (q : Distribution B) : Prop :=
  marginal q (inclusion h) = p

theorem Preserves.refl (p : Distribution A) : Preserves Subset.rfl p p := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_id (μ := (p : Measure (A → Bool)))

theorem Preserves.trans {p : Distribution A} {q : Distribution B} {r : Distribution C}
    {h : A ⊆ B} {k : B ⊆ C} (hp : Preserves h p q) (hq : Preserves k q r) :
    Preserves (h.trans k) p r := by
  unfold Preserves at *
  rw [← hp, ← hq, marginal_comp]
  rfl

/-- Data of actions and equations supplied on each admissible set. -/
structure System (V E γ : Type*) where
  admissible : Set V → Prop
  owner : E → V
  act : ∀ A : Set V, γ → (A → Bool) → A → Bool
  test : ∀ A : Set V, E → ℕ → Set (A → Bool)
  measurable : ∀ A, admissible A → ∀ a, Measurable (act A a)
  commutes : ∀ {A B}, admissible A → admissible B → ∀ h : A ⊆ B, ∀ a x,
    cut (inclusion h) (act B a x) = act A a (cut (inclusion h) x)
  factors : ∀ {A B}, admissible A → admissible B → ∀ h : A ⊆ B, ∀ e, owner e ∈ A →
    ∀ n x, cut (inclusion h) x ∈ test A e n ↔ x ∈ test B e n

namespace System

variable {S : System V E γ} {v : Filter ℕ}

def active (S : System V E γ) (A : Set V) := {e | S.owner e ∈ A}

def Good (S : System V E γ) (v : Filter ℕ) (A : Set V) (ν : Distribution A) : Prop :=
  S.admissible A ∧ (∀ a, ν.map (S.act A a) = ν) ∧
    Recurs ν v (fun e : S.active A => S.test A e.val)

end System

end Idempotent_Ultrafilters.Law.Cube
