module

public import Idempotent_Ultrafilters.ProjectiveCube
public import Idempotent_Ultrafilters.LawRecurrence

/-!
# Transfer through a directed limit of cube laws

Invariance follows by uniqueness of the limit after commuting each
transformation with restriction. Recurrence is different: for each finite
list only one earlier stage is used, so no uncountable intersection of
events of probability one is taken.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Idempotent_Ultrafilters.Law.Cube

variable {V W E γ ι : Type*} {K : ι → Set V} {μ : ∀ i, ProbabilityMeasure (K i → Bool)}
    {ν : ProbabilityMeasure (V → Bool)} {v : Filter ℕ}

/-- In particular a prescribed joint law of any initial collection of bits
survives the limit, including an independent fair-coin law. -/
theorem Realizes.restrict (h : Realizes K μ ν) (i : ι) (f : W → K i) :
    marginal ν (fun w => (f w).val) = marginal (μ i) f := by
  rw [← h i, marginal_comp]
  rfl

theorem Realizes.ae (h : Realizes K μ ν) (i : ι) {P : (K i → Bool) → Prop}
    (ha : ∀ᵐ x ∂(μ i : Measure (K i → Bool)), P x) :
    ∀ᵐ x ∂(ν : Measure (V → Bool)), P (cut (Subtype.val : K i → V) x) := by
  rw [← h i] at ha
  exact ae_of_ae_map (cut_measurable _).aemeasurable ha

theorem Realizes.invariant [Nonempty ι] (h : Realizes K μ ν)
    (hd : Directed (· ⊆ ·) K) (hc : ∀ x, ∃ i, x ∈ K i)
    {T : (V → Bool) → V → Bool} (ht : Measurable T)
    (S : ∀ i, (K i → Bool) → K i → Bool)
    (hs : ∀ i, Measurable (S i)) (hi : ∀ i, (μ i).map (S i) = μ i)
    (he : ∀ i x, cut (Subtype.val : K i → V) (T x) =
      S i (cut (Subtype.val : K i → V) x)) : ν.map T = ν := by
  refine Realizes.unique (μ := μ) ?_ h hd hc
  intro i
  have e : marginal (ν.map T) (Subtype.val : K i → V) =
      (marginal ν (Subtype.val : K i → V)).map (S i) := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold marginal
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (cut_measurable _) ht, Measure.map_map (hs i) (cut_measurable _)]
    exact congrArg (fun f => (ν : Measure (V → Bool)).map f) (funext (he i))
  rw [e, h i, hi i]

/-- Every finite demand on the full law can be discharged by finitely many
demands in some stage. Each stage may use its own indexing type. -/
def LocalLists (K : ι → Set V) {F : ι → Type*}
    (Q : ∀ i, F i → ℕ → Set (K i → Bool)) (P : E → ℕ → Set (V → Bool)) : Prop :=
  ∀ A : Finset E, ∃ i, ∃ B : Finset (F i), ∀ n x,
    (∀ b ∈ B, cut (Subtype.val : K i → V) x ∈ Q i b n) → ∀ a ∈ A, x ∈ P a n

theorem Realizes.recurs (h : Realizes K μ ν) {F : ι → Type*}
    {Q : ∀ i, F i → ℕ → Set (K i → Bool)} {P : E → ℕ → Set (V → Bool)}
    (hr : ∀ i, Recurs (μ i) v (Q i)) (hl : LocalLists K Q P) :
    Recurs ν v P := by
  intro H hH A
  obtain ⟨i, B, he⟩ := hl A
  filter_upwards [h.ae i (hr i H hH B)] with x hx
  intro b
  obtain ⟨n, hn, hb, hf⟩ := hx b
  exact ⟨n, hn, hb, he n x hf⟩

theorem localLists_of_cover [Nonempty ι] {L : ι → Set E}
    (hd : Directed (· ⊆ ·) L) (hc : ∀ e, ∃ i, e ∈ L i)
    {Q : ∀ i, L i → ℕ → Set (K i → Bool)} {P : E → ℕ → Set (V → Bool)}
    (he : ∀ i e n x, cut (Subtype.val : K i → V) x ∈ Q i e n ↔ x ∈ P e.val n) :
    LocalLists K Q P := by
  classical
  intro A
  obtain ⟨i, hi⟩ := covers_finite hd hc A
  let f (e : A) : L i := ⟨e.val, hi e.property⟩
  refine ⟨i, A.attach.image f, ?_⟩
  intro n x h e he'
  let a : A := ⟨e, he'⟩
  exact (he i (f a) n x).mp (h (f a) (Finset.mem_image_of_mem f (Finset.mem_attach A a)))

/-- Limit step for an arbitrary directed system. It needs no topology on
the full uncountable cube and no bound on the cofinality of the stages. -/
theorem Projective.invariant_recurring_limit [Nonempty ι] (h : Projective K μ)
    (hd : Directed (· ⊆ ·) K) (hc : ∀ x, ∃ i, x ∈ K i)
    {T : γ → (V → Bool) → V → Bool} (ht : ∀ a, Measurable (T a))
    (S : ∀ i, γ → (K i → Bool) → K i → Bool)
    (hs : ∀ i a, Measurable (S i a)) (hi : ∀ i a, (μ i).map (S i a) = μ i)
    (he : ∀ i a x, cut (Subtype.val : K i → V) (T a x) =
      S i a (cut (Subtype.val : K i → V) x))
    {F : ι → Type*} {Q : ∀ i, F i → ℕ → Set (K i → Bool)}
    {P : E → ℕ → Set (V → Bool)}
    (hr : ∀ i, Recurs (μ i) v (Q i)) (hl : LocalLists K Q P) :
    ∃ ν, Realizes K μ ν ∧ (∀ a, ν.map (T a) = ν) ∧ Recurs ν v P := by
  obtain ⟨ν, hν, _⟩ := h.limit hd hc
  exact ⟨ν, hν, fun a => hν.invariant hd hc (ht a) (fun i => S i a)
    (fun i => hs i a) (fun i => hi i a) (fun i => he i a), hν.recurs hr hl⟩

end Idempotent_Ultrafilters.Law.Cube
