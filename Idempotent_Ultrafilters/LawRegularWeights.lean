module

public import Idempotent_Ultrafilters.DyadicRegular

/-!
# Two-sided inner approximation relative to a prefix law

The approximating sets live in the transitive model. At each finite
level their combined trace has large mass for the given prefix weights.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Mass

abbrev Weights := (n : ℕ) → (Fin n → Bool) → ℝ

def Weighted (M : Set V) (A : Mixed.Family) (w : Weights) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Bool → Mixed.Family, (∀ b, Closed M (K b)) ∧
    (∀ b, ∀ X ∈ K b, X ∈ A ↔ b = true) ∧
    ∀ n, 1 - ε < ∑ b ∈ live K n, w n b

noncomputable def uniform : Weights := fun n _ => 1 / 2 ^ n

theorem weighted_uniform (M : Set V) (A : Mixed.Family) :
    Weighted M A uniform ↔ Regular M A := by
  simp only [Weighted,Regular,uniform,density,Finset.sum_const,nsmul_eq_mul,mul_one_div]

theorem Weighted.transfer {M N : Set V} {A : Mixed.Family} {w : Weights}
    (a : Weighted M A w) (h : TransitiveZF M) (hn : TransitiveZF N)
    (same : reals M = reals N) : Weighted N A w := by
  intro ε he
  obtain ⟨K,f,g⟩ := a ε he
  exact ⟨K,fun b => (f b).transfer h hn same,g⟩

/-- The event witnessing a prescribed word need not have dyadic mass. -/
def Realized {M : Set V} (d : Space M) (t : ℕ → V) (w : Weights) : Prop :=
  ∀ n (b : Fin n → Bool), ∃ v, d.Event v ∧ volume d.w v = w n b ∧
    ∀ H, d.site.GroundGeneric H →
      (d.Hit H v ↔ ∀ i, (d.Hit H (t (i : Fin n).val) ↔ b i = true))

end Idempotent_Ultrafilters.Universe.Dyadic
