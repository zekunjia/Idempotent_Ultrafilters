module

public import Idempotent_Ultrafilters.MassCutCode
public import Idempotent_Ultrafilters.MassTraceLimit
public import Idempotent_Ultrafilters.MassEmpirical

/-! # Internal finite charges and pointwise limits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter

/-- Finite additivity on internal sets, with total mass concentrated on X.
Only the lower rational comparisons need to be internal. -/
structure Charge (M : Set V) (X : V) (w : V → ℝ) : Prop where
  coded : Internal M w
  bounded : ∀ A ∈ M, w A ∈ Icc (0 : ℝ) 1
  total : w X = 1
  support : ∀ A ∈ M, w A = w (A ∩ X)
  add : ∀ A ∈ M, ∀ B ∈ M, (∀ z ∈ A, z ∉ B) → w (A ∪ B) = w A + w B

variable {X : V} {w : V → ℝ}

theorem Charge.empirical (h : TransitiveZF M) (mx : X ∈ M)
    (fx : FiniteV X) (ne : ∃ z, z ∈ X) : Charge M X (frequency X) where
  coded a := frequency_cut h (Term.param mx) a
  bounded _ _ := ⟨frequency_nonneg ..,frequency_le_one ..⟩
  total := frequency_self fx ne
  support A _ := by
    have e : X ∩ (A ∩ X) = X ∩ A := by
      ext z
      simp only [ZFSet.mem_inter]
      tauto
    rw [frequency,frequency,e]
  add _ _ _ _ d := frequency_union fx d

/-- The family must have uniform codes, not just a code for each member. -/
def Family (M : Set V) (v : V → V → ℝ) :=
  ∀ {k} {i a : Env k → V}, Term M i → Term M a → Cut M (fun t => v (i t) (a t))

noncomputable def limit (u : Ultrafilter V) (v : V → V → ℝ) (a : V) :=
  ulim u (fun i => v i a)

variable {u : Ultrafilter V} {v : V → V → ℝ}

theorem Charge.limit (h : TransitiveZF M) (tr : Trace M u.toFilter)
    (d : Family M v) (ev : ∀ᶠ i in u, Charge M X (v i)) :
    Charge M X (Mass.limit u v) := by
  have bd {A : V} (ma : A ∈ M) : ∀ᶠ i in u, v i A ∈ Icc (0 : ℝ) 1 :=
    ev.mono fun _ e => e.bounded A ma
  refine ⟨?_,fun _ ma => ulim_mem (bd ma),ulim_eq_const (ev.mono fun _ e => e.total),?_,?_⟩
  · intro k x hx
    exact Cut.ulim (w := fun t i => v i (x t)) (d (first M k) hx.weaken)
      tr h (fun t ht => bd (hx.closed t ht))
  · intro A ma
    exact ulim_congr (ev.mono fun _ e => e.support A ma)
  · intro A ma B mb dis
    exact (ulim_congr (ev.mono fun _ e => e.add A ma B mb dis)).trans (ulim_add (bd ma) (bd mb))

end Idempotent_Ultrafilters.Universe.Mass
