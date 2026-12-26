module

public import Idempotent_Ultrafilters.MassPull
public import Idempotent_Ultrafilters.MassCutSum

/-!
# Symmetrization of internal charges by finite averaging

Each action must be internal, but the list of actions may be external.
Internality of the average follows from finite sums of lower cuts and
division by a positive natural number.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M : Set V} {X Γ : V} {w : V → ℝ} {k : ℕ} {ι : Type*}

theorem Cut.sum {f : ι → Env k → ℝ} (h : TransitiveZF M) (F : Finset ι)
    (hf : ∀ j ∈ F, Cut M (f j)) : Cut M (fun v => ∑ j ∈ F, f j v) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Cut.zero (k := k) h
  | @insert j F out ih =>
    simp only [Finset.sum_insert out]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) h

theorem Cut.div_nat {f : Env k → ℝ} (cf : Cut M f) (h : TransitiveZF M)
    {n : ℕ} (hn : 0 < n) : Cut M (fun v => f v / n) where
  nonneg v hv := div_nonneg (cf.nonneg v hv) (Nat.cast_nonneg _)
  lower σ i j hi hj := by
    apply (cf.lower σ (times h hi (Term.param (nat_mem_model h n))) hj).congr
    intro v _
    rw [lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
    have e : frac (i v * n) (j v) = frac (i v) (j v) * n := by
      unfold frac
      rw [Nat.cast_mul]
      ring
    rw [e]

noncomputable def mean (F : Finset ι) (v : ι → V → ℝ) (B : V) :=
  (∑ j ∈ F, v j B) / F.card

variable {F : Finset ι} {v : ι → V → ℝ} {B : V} {r : ℝ}

theorem mean_le (ne : F.Nonempty) (b : ∀ j ∈ F, v j B ≤ r) : mean F v B ≤ r := by
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  apply (div_le_iff₀ pos).mpr
  apply (Finset.sum_le_sum b).trans
  simp [mul_comm]

theorem le_mean (ne : F.Nonempty) (b : ∀ j ∈ F, r ≤ v j B) : r ≤ mean F v B := by
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  apply (le_div_iff₀ pos).mpr
  apply le_trans _ (Finset.sum_le_sum b)
  simp [mul_comm]

theorem mean_eq (ne : F.Nonempty) (b : ∀ j ∈ F, v j B = r) : mean F v B = r :=
  le_antisymm (mean_le ne (fun j hj => (b j hj).le)) (le_mean ne fun j hj => (b j hj).ge)

theorem Charge.mean (h : TransitiveZF M) (ne : F.Nonempty)
    (hv : ∀ j ∈ F, Charge M X (v j)) : Charge M X (Mass.mean F v) := by
  refine ⟨?_,?_,mean_eq ne fun j hj => (hv j hj).total,?_,?_⟩
  · intro l a ha
    exact (Cut.sum (f := fun j t => v j (a t)) h F
      (fun j hj => (hv j hj).coded ha)).div_nat h (Finset.card_pos.mpr ne)
  · intro A ma
    exact ⟨le_mean ne fun j hj => ((hv j hj).bounded A ma).1,
      mean_le ne fun j hj => ((hv j hj).bounded A ma).2⟩
  · intro A ma
    unfold Mass.mean
    exact congrArg (fun z : ℝ => z / F.card)
      (Finset.sum_congr rfl fun j hj => (hv j hj).support A ma)
  · intro A ma B mb dis
    unfold Mass.mean
    rw [← add_div,← Finset.sum_add_distrib]
    exact congrArg (fun z : ℝ => z / F.card)
      (Finset.sum_congr rfl fun j hj => (hv j hj).add A ma B mb dis)

/-- Left composition by each action permutes the finite family on the
support. The averaged charge is invariant and inherits common bounds. -/
theorem Charge.average (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M)
    (fin : FiniteV Γ) (ne : ∃ g, g ∈ Γ) (f : V → V → V)
    (hf : ∀ g ∈ Γ, Endomap M (f g)) (into : ∀ g ∈ Γ, ∀ x ∈ X, f g x ∈ X)
    (act : ∀ g ∈ Γ, ∃ σ : V → V, BijOn σ {j | j ∈ Γ} {j | j ∈ Γ} ∧
      ∀ j ∈ Γ, ∀ x ∈ X, f g (f j x) = f (σ j) x) :
    ∃ z, Charge M X z ∧ (∀ g ∈ Γ, ∀ B, z (inverse X (f g) B) = z B) ∧
      (∀ B r, (∀ j ∈ Γ, w (inverse X (f j) B) ≤ r) → z B ≤ r) ∧
      (∀ B r, (∀ j ∈ Γ, w (inverse X (f j) B) = r) → z B = r) ∧
      ∀ B r, (∀ j ∈ Γ, r ≤ w (inverse X (f j) B)) → r ≤ z B := by
  let F := (show {j | j ∈ Γ}.Finite from fin).toFinset
  have mem (j : V) : j ∈ F ↔ j ∈ Γ := Set.Finite.mem_toFinset _
  have node : F.Nonempty := ne.imp fun j hj => (mem j).mpr hj
  let v (j : V) := Mass.push X w (f j)
  have valid (j : V) (hj : j ∈ F) : Charge M X (v j) :=
    hw.push h mx (hf j ((mem _).mp hj)) (into j ((mem _).mp hj))
  refine ⟨Mass.mean F v,Charge.mean h node valid,?_,?_,?_,?_⟩
  · intro g hg B
    obtain ⟨σ,bij,comp⟩ := act g hg
    unfold Mass.mean
    apply congrArg (fun z : ℝ => z / F.card)
    apply Finset.sum_bij (fun j _ => σ j)
    · exact fun j hj => (mem _).mpr (bij.mapsTo ((mem j).mp hj))
    · exact fun i hi j hj e => bij.injOn ((mem _).mp hi) ((mem _).mp hj) e
    · intro j hj
      obtain ⟨a,ha,e⟩ := bij.surjOn ((mem j).mp hj)
      exact ⟨a,(mem a).mpr ha,e⟩
    · intro j hj
      have mj := (mem j).mp hj
      change w (inverse X (f j) (inverse X (f g) B)) = w (inverse X (f (σ j)) B)
      rw [inverse_comp (into j mj)]
      apply congrArg w
      ext x
      rw [mem_inverse,mem_inverse]
      exact and_congr_right fun hx => by rw [Function.comp_apply,comp j mj x hx]
  · exact fun _ _ b => mean_le node fun j hj => b j ((mem j).mp hj)
  · exact fun _ _ b => mean_eq node fun j hj => b j ((mem j).mp hj)
  · exact fun _ _ b => le_mean node fun j hj => b j ((mem j).mp hj)

end Idempotent_Ultrafilters.Universe.Mass
