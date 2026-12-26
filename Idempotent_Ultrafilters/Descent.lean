module

public import Idempotent_Ultrafilters.Reduction
public import Idempotent_Ultrafilters.Slow
public import Mathlib.Order.WellFounded

/-!
# Descent by strict reductions

The relation below records exactly two operations used in the diagonal argument:
reducibility of the next ultrafilter to a common oracle, and strict simulation of
all finite-depth queries at that oracle. An ordered-product presentation with a
slow quotient of the inner factor supplies both operations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

private def history (F : Set ℕ → Set ℕ) (n : ℕ) : Prop :=
  n ∈ F {i | ∃ _ : i < n, history F i}
termination_by n

/-- Causality with a strict read bound allows feedback on the same input. -/
theorem Strict.fixed_point {F : Set ℕ → Set ℕ} (hf : Strict F) : ∃ x, x = F x := by
  refine ⟨{n | history F n}, ?_⟩
  ext n
  change history F n ↔ _
  rw [history]
  apply hf
  intro i hi
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩

/-- Simultaneous fixed point: each output occupies one column of the input. -/
theorem fixed_columns {T : ℕ → Set ℕ → Set ℕ} (ht : ∀ n, Strict (T n)) :
    ∃ x, ∀ n, Nat.pair n ⁻¹' x = T n x := by
  let F : Set ℕ → Set ℕ := fun x => {k | k.unpair.2 ∈ T k.unpair.1 x}
  have hf : Strict F := by
    intro k x y hxy
    exact ht _ _ x y fun i hi => hxy i (lt_of_lt_of_le hi (Nat.unpair_right_le k))
  obtain ⟨x, hx⟩ := hf.fixed_point
  refine ⟨x, fun n => ?_⟩
  ext i
  change Nat.pair n i ∈ x ↔ _
  exact (Set.ext_iff.mp hx _).trans (by simp [F])

/-- The smaller ultrafilter is definable from an oracle that admits strict
simulation of all its finite-depth reductions by the larger ultrafilter. -/
def Descends (q p : Ultrafilter ℕ) : Prop :=
  ∃ (U : Ultrafilter ℕ) (r : ℕ), Red U r (fun x => x ∈ q) ∧
    ∀ (s : ℕ) (D : Set ℕ → Prop), Red U s D →
      ∃ K, Strict K ∧ ∀ x, D x ↔ K x ∈ p

theorem Descends.of_product {p q V W : Ultrafilter ℕ} {a b h : ℕ → ℕ} {r : ℕ}
    (hNP : ∀ f : ℕ → ℕ, ¬ PPoint (V.map f)) (hV : Free V)
    (hprod : ∀ R : Set (ℕ × ℕ), Product V W R ↔ (fun n => (a n, b n)) ⁻¹' R ∈ p)
    (hb : ∀ n, b n ≤ n) (hs : Slow W h) (hr : Red (W.map h) r (fun x => x ∈ q)) :
    Descends q p :=
  ⟨W.map h, r, hr, fun _ _ hD => strict_reduction_of_no_image hNP hV hprod hb hs hD⟩

theorem Descends.reads {p q : Ultrafilter ℕ} (hd : Descends q p) :
    ∃ F, Reads F ∧ ∀ x, x ∈ q ↔ F x ∈ p := by
  obtain ⟨_, _, hr, hs⟩ := hd
  obtain ⟨K, hk, he⟩ := hs _ _ hr
  exact ⟨K, hk.reads, he⟩

private theorem chain_reads {p : ℕ → Ultrafilter ℕ}
    (hp : ∀ n, Descends (p (n+1)) (p n)) (n m : ℕ) :
    ∃ F, Reads F ∧ ∀ x, x ∈ p (n+m) ↔ F x ∈ p n := by
  induction m with
  | zero => exact ⟨_, Reads.preimage id, fun _ => Iff.rfl⟩
  | succ m ih =>
    obtain ⟨F, hf, he⟩ := ih
    obtain ⟨G, hg, hg'⟩ := (hp (n+m)).reads
    exact ⟨_, hf.comp hg, fun x => (hg' x).trans (he (G x))⟩

/-- Each stage can check rejection by all later stages. The depth of its
reduction is one above that for the immediate successor, independent of distance. -/
theorem strict_tail {p : ℕ → Ultrafilter ℕ} (hp : ∀ n, Descends (p (n+1)) (p n))
    (n : ℕ) : ∃ T, Strict T ∧ ∀ x, T x ∈ p n ↔
      ∀ j : ℕ, Nat.pair (n+1+j) ⁻¹' x ∉ p (n+1+j) := by
  obtain ⟨U, r, hr, hs⟩ := hp n
  have hred : Red U (r+1) (fun x => ∀ j : ℕ, Nat.pair (n+1+j) ⁻¹' x ∉ p (n+1+j)) := by
    refine .inf (fun j x => Nat.pair (n+1+j) ⁻¹' x ∉ p (n+1+j)) ?_
    intro j
    obtain ⟨F, hf, he⟩ := chain_reads hp (n+1) j
    simp only [he]
    exact (hr.precomp (hf.comp (Reads.preimage (Nat.pair (n+1+j))))).neg
  obtain ⟨T, ht, he⟩ := hs _ _ hred
  exact ⟨T, ht, fun x => (he x).symm⟩

private theorem no_tail_pattern (E : ℕ → Prop)
    (he : ∀ n, E n ↔ ∀ j : ℕ, ¬ E (n+1+j)) : False := by
  have hnone : ∀ n, ¬ E n := by
    intro n hn
    have h := (he n).mp hn
    apply h 0
    apply (he (n+1)).mpr
    intro j
    rw [Nat.add_assoc]
    exact h (1+j)
  exact hnone 0 ((he 0).mpr fun j => hnone (0+1+j))

theorem wellFounded_descent : WellFounded Descends := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨?_⟩
  rintro ⟨p, hp⟩
  choose T ht he using strict_tail hp
  obtain ⟨x, hx⟩ := fixed_columns ht
  apply no_tail_pattern (fun n => Nat.pair n ⁻¹' x ∈ p n)
  intro n
  rw [hx n]
  exact he n x

/-- If no P-point exists, minimize among ordered products and use a slow quotient
of the inner factor as an oracle. Any successful product reduction would descend. -/
theorem avoidance_of_no_ppoint (hNP : ∀ U : Ultrafilter ℕ, Free U → ¬ PPoint U) :
    ∃ U, Free U ∧ AvoidsProducts U := by
  let products : Set (Ultrafilter ℕ) :=
    {p | ∃ V W, Free V ∧ Free W ∧ p = tensor V W}
  have hh : Free (Filter.hyperfilter ℕ) :=
    fun n => Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)
  have hne : products.Nonempty := ⟨_, _, _, hh, hh, rfl⟩
  obtain ⟨_, ⟨V, W, hV, hW, rfl⟩, hmin⟩ := wellFounded_descent.has_min products hne
  obtain ⟨h, hs⟩ := exists_slow hW (hNP W hW)
  refine ⟨W.map h, hs.1, ?_⟩
  intro V' W' hV' hW' r hr
  apply hmin (tensor V' W') ⟨V', W', hV', hW', rfl⟩
  exact Descends.of_product (a := fun k => k.unpair.1) (b := fun k => k.unpair.2)
    (fun _ hp => hNP _ hp.1 hp) hV (tensor_mem V W) Nat.unpair_right_le hs hr

end Idempotent_Ultrafilters
