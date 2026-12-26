module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Baire approximation and rigidity of one membership bit

A Baire decision is typically unchanged by a sufficiently late coordinate flip.
A free ultrafilter instead reverses its decision whenever the flipped mask belongs
to it. Using a mask that separates two ultrafilters also rules out simulating
one by a single bit of the other and two Baire decisions.
-/

@[expose] public section

open Set Filter Topology

namespace Idempotent_Ultrafilters.Cantor

/-- A sequence of homeomorphisms converging pointwise to the identity
eventually preserves any fixed Baire decision at a residual set of points. -/
theorem stable {X : Type*} [TopologicalSpace X] (f : ℕ → X ≃ₜ X)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x)) {H : Set X}
    (h : BaireMeasurableSet H) :
    ∀ᶠ x in residual X, ∀ᶠ n in atTop, f n x ∈ H ↔ x ∈ H := by
  obtain ⟨O, ho, hO⟩ := h.residualEq_isOpen
  have eq := eventuallyEqSet_iff.mp hO
  have moved : ∀ᶠ x in residual X, ∀ n, f n x ∈ H ↔ f n x ∈ O := by
    refine eventually_countable_forall.mpr fun n => ?_
    exact (tendsto_residual_of_isOpenMap (f n).continuous (f n).isOpenMap).eventually eq
  filter_upwards [eq, moved, eventuallyEqSet_iff.mp (closure_residualEq ho.isLocallyClosed)]
    with x hx hx' hcl
  by_cases hxo : x ∈ O
  · filter_upwards [((lim x).eventually (ho.eventually_mem hxo))] with n hn
    exact iff_of_true ((hx' n).mpr hn) (hx.mpr hxo)
  · have hxc : x ∈ (closure O)ᶜ := fun hxcl => hxo (hcl.mp hxcl)
    filter_upwards [((lim x).eventually (isClosed_closure.isOpen_compl.eventually_mem hxc))]
      with n hn
    exact iff_of_false (fun hy => hn (subset_closure ((hx' n).mp hy))) (hxo ∘ hx.mp)

/-- Characteristic functions use true for membership. -/
def accepted (U : Ultrafilter ℕ) : Set (ℕ → Bool) :=
  {x | {i | x i = true} ∈ U}

open scoped Classical in
/-- Complement the coordinates of a mask, starting at a given cutoff. -/
noncomputable def flip (A : Set ℕ) (k : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => if k ≤ i ∧ i ∈ A then !(x i) else x i

theorem flip_involutive (A : Set ℕ) (k : ℕ) : Function.Involutive (flip A k) := by
  intro x
  funext i
  by_cases h : k ≤ i ∧ i ∈ A <;> simp [flip, h]

theorem continuous_flip (A : Set ℕ) (k : ℕ) : Continuous (flip A k) := by
  apply continuous_pi
  intro i
  by_cases h : k ≤ i ∧ i ∈ A
  · simpa [flip, h, Function.comp_def] using
      (continuous_of_discreteTopology (f := Bool.not)).comp
        (continuous_apply (A := fun _ : ℕ => Bool) i)
  · simpa [flip, h] using (continuous_apply (A := fun _ : ℕ => Bool) i)

noncomputable def flipHomeo (A : Set ℕ) (k : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := flip A k
  invFun := flip A k
  left_inv := flip_involutive A k
  right_inv := flip_involutive A k
  continuous_toFun := continuous_flip A k
  continuous_invFun := continuous_flip A k

theorem flip_lim (A : Set ℕ) (x : ℕ → Bool) :
    Tendsto (fun k => flipHomeo A k x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  change x i = flip A k x i
  simp [flip, not_le.mpr hk]

variable {U V : Ultrafilter ℕ} {A : Set ℕ}

theorem flip_mem (hf : Free U) (hA : A ∈ U) (k : ℕ) (x : ℕ → Bool) :
    flipHomeo A k x ∈ accepted U ↔ x ∉ accepted U := by
  change {i | flip A k x i = true} ∈ U ↔ {i | x i = true} ∉ U
  rw [← Ultrafilter.compl_mem_iff_notMem]
  apply Filter.congr_sets (f := (U : Filter ℕ))
  filter_upwards [hf.tail k, hA] with i hi hi'
  change flip A k x i = true ↔ ¬ x i = true
  simp [flip, show k ≤ i from hi, hi']

theorem flip_notMem (hA : A ∉ U) (k : ℕ) (x : ℕ → Bool) :
    flipHomeo A k x ∈ accepted U ↔ x ∈ accepted U := by
  change {i | flip A k x i = true} ∈ U ↔ {i | x i = true} ∈ U
  apply Filter.congr_sets (f := (U : Filter ℕ))
  filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hA] with i hi
  simp [flip, show i ∉ A from hi]

theorem not_baire (hf : Free U) : ¬ BaireMeasurableSet (accepted U) := by
  intro h
  have ht := stable (flipHomeo univ) (flip_lim univ) h
  obtain ⟨x, hx⟩ := (dense_of_mem_residual ht).nonempty
  obtain ⟨k, hk⟩ := (show ∀ᶠ n in atTop, flipHomeo univ n x ∈ accepted U ↔
    x ∈ accepted U from hx).exists
  exact iff_not_self (hk.symm.trans (flip_mem hf (A := univ) univ_mem k x))

/-- A free ultrafilter representable by two Baire pieces split according to one
membership query must be the queried ultrafilter. -/
theorem rigid (hf : Free V) {H₀ H₁ : Set (ℕ → Bool)}
    (h₀ : BaireMeasurableSet H₀) (h₁ : BaireMeasurableSet H₁)
    (e : accepted V = (accepted U ∩ H₁) ∪ ((accepted U)ᶜ ∩ H₀)) : V = U := by
  apply Eq.symm
  apply Ultrafilter.eq_of_le
  intro A hA
  by_contra hn
  have ht := (stable (flipHomeo A) (flip_lim A) h₀).and
    (stable (flipHomeo A) (flip_lim A) h₁)
  obtain ⟨x, hx₀, hx₁⟩ := (dense_of_mem_residual ht).nonempty
  obtain ⟨k, hk₀, hk₁⟩ := (Filter.Eventually.and hx₀ hx₁).exists
  have same : flipHomeo A k x ∈ accepted V ↔ x ∈ accepted V := by
    rw [e]
    simp only [mem_union, mem_inter_iff, mem_compl_iff, flip_notMem hn, hk₀, hk₁]
  exact iff_not_self (same.symm.trans (flip_mem hf hA k x))

/-- For two independent inputs, even a list of two Baire guesses cannot
always contain the pair of ultrafilter decisions on a residual square. -/
theorem no_two_guesses {E : Ultrafilter ℕ} (hf : Free E)
    (f : Bool → Bool → Set ((ℕ → Bool) × (ℕ → Bool)))
    (h : ∀ b j, BaireMeasurableSet (f b j)) {O : Set (ℕ → Bool)}
    (hO : O ∈ residual (ℕ → Bool)) :
    ¬ ∀ x ∈ O, ∀ y ∈ O, ∃ b : Bool,
      (x ∈ accepted E ↔ (x,y) ∈ f b false) ∧ (y ∈ accepted E ↔ (x,y) ∈ f b true) := by
  intro guess
  let C := ℕ → Bool
  let L := fun k => (flipHomeo univ k).prodCongr (Homeomorph.refl C)
  let R := fun k => (Homeomorph.refl C).prodCongr (flipHomeo univ k)
  have limL : ∀ z, Tendsto (fun k => L k z) atTop (𝓝 z) :=
    fun z => (flip_lim univ z.1).prodMk_nhds tendsto_const_nhds
  have limR : ∀ z, Tendsto (fun k => R k z) atTop (𝓝 z) :=
    fun z => tendsto_const_nhds.prodMk_nhds (flip_lim univ z.2)
  have square : ∀ᶠ z : C × C in residual (C × C), z.1 ∈ O ∧ z.2 ∈ O := by
    exact ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually
      (eventually_mem_set.mpr hO)).and
      ((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually
        (eventually_mem_set.mpr hO))
  have inO (T : ℕ → C × C ≃ₜ C × C) :
      ∀ᶠ z in residual (C × C), ∀ k, (T k z).1 ∈ O ∧ (T k z).2 ∈ O :=
    eventually_countable_forall.mpr fun k =>
      (tendsto_residual_of_isOpenMap (T k).continuous (T k).isOpenMap).eventually square
  have stableBoth : ∀ᶠ z in residual (C × C), ∀ b j, ∀ᶠ k in atTop,
      (L k z ∈ f b j ↔ z ∈ f b j) ∧ (R k z ∈ f b j ↔ z ∈ f b j) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
    filter_upwards [stable L limL (h b j), stable R limR (h b j)] with z hl hr
    exact hl.and hr
  obtain ⟨z, ⟨hx, hy⟩, hl, hr, hs⟩ :=
    (dense_of_mem_residual (square.and ((inO L).and ((inO R).and stableBoth)))).nonempty
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun b => eventually_all.mpr (hs b)).exists
  obtain ⟨a, ha₀, ha₁⟩ := guess z.1 hx z.2 hy
  obtain ⟨b, hb₀, _⟩ := guess _ (hl k).1 _ (hl k).2
  obtain ⟨c, hc₀, hc₁⟩ := guess _ (hr k).1 _ (hr k).2
  have hflip := flip_mem hf (A := univ) univ_mem k
  have hab : a ≠ b := by
    rintro rfl
    exact iff_not_self (ha₀.trans ((hk a false).1.symm.trans (hb₀.symm.trans (hflip z.1))))
  have hac : a ≠ c := by
    rintro rfl
    exact iff_not_self (ha₁.trans ((hk a true).2.symm.trans (hc₁.symm.trans (hflip z.2))))
  have hbc : b ≠ c := by
    rintro rfl
    exact iff_not_self (hc₀.trans ((hk b false).2.trans
      ((hk b false).1.symm.trans (hb₀.symm.trans (hflip z.1)))))
  have pigeon : ∀ i j l : Bool, i ≠ j → i ≠ l → j ≠ l → False := by decide
  exact pigeon a b c hab hac hbc

end Idempotent_Ultrafilters.Cantor
