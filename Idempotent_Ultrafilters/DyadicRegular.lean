module

public import Idempotent_Ultrafilters.DyadicCode
public import Idempotent_Ultrafilters.MassAtom

/-! # Internal regularity by dyadic inner approximation

For closed sets of binary sequences the mass is the decreasing limit
of the proportions of live strings. A lower bound on all these
proportions is used here, so no external completion of the model's
measure space is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Rel.Profile Filter Set
open scoped Classical

variable {M N : Set V} {Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop}

def Matches {n : ℕ} (w : Fin n → Bool) (X : Set ℕ) : Prop :=
  ∀ i : Fin n, i.val ∈ X ↔ w i = true

noncomputable def live (K : Bool → Mixed.Family) (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w => ∃ b, ∃ X ∈ K b, Matches w X

noncomputable def density (K : Bool → Mixed.Family) (n : ℕ) : ℝ :=
  (live K n).card / (2 : ℝ) ^ n

/-- Both halves have internal closed subsets whose union leaves
arbitrarily little mass uncovered. -/
def Regular (M : Set V) (A : Mixed.Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Bool → Mixed.Family, (∀ b, Closed M (K b)) ∧
    (∀ b, ∀ X ∈ K b, X ∈ A ↔ b = true) ∧ ∀ n, 1 - ε < density K n

theorem Regular.transfer {A : Mixed.Family} (a : Regular M A) (h : TransitiveZF M)
    (hn : TransitiveZF N) (same : reals M = reals N) : Regular N A := by
  intro ε he
  obtain ⟨K,f,g⟩ := a ε he
  exact ⟨K,fun b => (f b).transfer h hn same,g⟩

private theorem matched (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : LocalTest M Q) (hf : FiniteTest Q) {n : ℕ} (w : Fin n → Bool) :
    ∀ᶠ m : ℕ in atTop, ∀ X R U, Matches w X → (∀ i < m, Q i X R U) →
      ∃ Y ∈ projection M Q, Matches w Y := by
  by_cases e : ∃ Y ∈ projection M Q, Matches w Y
  · exact Eventually.of_forall fun _ _ _ _ _ _ => e
  let A := {i : ℕ | ∃ hi : i < n, w ⟨i,hi⟩ = true}
  have ma := Two.finite_real h ((finite_Iio n).subset (show A ⊆ Iio n from
    fun _ ⟨hi,_⟩ => hi))
  have eq (i : ℕ) (hi : i < n) : i ∈ A ↔ w ⟨i,hi⟩ = true :=
    ⟨fun ⟨_,a⟩ => a,fun a => ⟨hi,a⟩⟩
  by_contra! bad
  apply e
  have ex (m : ℕ) : ∃ X R U, (∀ i < m, Q i X R U) ∧
      ∀ i < m, i ∈ Iio n → (i ∈ X ↔ i ∈ A) := by
    obtain ⟨k,⟨X,R,U,ok,a,_⟩,le⟩ := (bad.and_eventually (eventually_ge_atTop m)).exists
    exact ⟨X,R,U,fun i hi => a i (hi.trans_le le),
      fun i _ hi => (ok ⟨i,hi⟩).trans (eq i hi).symm⟩
  obtain ⟨X,mx,ax⟩ := solve h hc hd hf (Two.finite_real h (finite_Iio n)) ma ex
  exact ⟨X,mx,fun i => (ax i.val i.isLt).trans (eq _ i.isLt)⟩

theorem saturation (h : TransitiveZF M) (hc : InternalChoice M)
    {T : Bool → ℕ → Set ℕ → Set ℕ → Set ℕ → Prop}
    (hd : ∀ b, LocalTest M (T b)) (hf : ∀ b, FiniteTest (T b)) (n : ℕ) :
    ∃ m : ℕ, ∀ b X R U, (∀ i < m, T b i X R U) →
      ∃ w ∈ live (fun a => projection M (T a)) n, Matches w X := by
  obtain ⟨m,em⟩ := (eventually_all.mpr fun b => eventually_all.mpr fun w : Fin n → Bool =>
    matched h hc (hd b) (hf b) w).exists
  refine ⟨m,fun b X R U a => ?_⟩
  let w := fun i : Fin n => Decidable.decide (i.val ∈ X)
  have mw : Matches w X := fun _ => decide_eq_true_iff.symm
  exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,em b w X R U mw a⟩,mw⟩

end Idempotent_Ultrafilters.Universe.Dyadic
