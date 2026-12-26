module

public import Idempotent_Ultrafilters.ProjectiveStages

/-! # Limit stages of subcube systems -/

@[expose] public section

open MeasureTheory Set Filter

namespace Idempotent_Ultrafilters.Law.Cube

variable {V E γ ι : Type*} {K : ι → Set V} {μ : ∀ i, Distribution (K i)}
    {A : Set V}

/-- The finite-coordinate extension theorem with an arbitrary target subset. -/
theorem Projective.on_subset [Nonempty ι] (h : Projective K μ)
    (hd : Directed (· ⊆ ·) K) (hs : ∀ i, K i ⊆ A) (hc : ∀ x ∈ A, ∃ i, x ∈ K i) :
    ∃ ν : Distribution A, ∀ i, Preserves (hs i) (μ i) ν := by
  let L (i : ι) : Set A := {x | x.val ∈ K i}
  let f (i : ι) (x : L i) : K i := ⟨x.val.val, x.property⟩
  let p (i : ι) := marginal (μ i) (f i)
  have hL : Directed (· ⊆ ·) L := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, fun _ e => hi e, fun _ e => hj e⟩
  have hp : Projective L p := by
    intro i j e
    have hsub : K i ⊆ K j := fun x hx => e (show (⟨x, hs i hx⟩ : A) ∈ L i from hx)
    unfold p
    rw [← h i j hsub, marginal_comp, marginal_comp]
    rfl
  obtain ⟨ν, hν, _⟩ := hp.limit hL (fun x => hc x.val x.property)
  refine ⟨ν, ?_⟩
  intro i
  let g (x : K i) : L i := ⟨inclusion (hs i) x, x.property⟩
  have he := hν.restrict i g
  unfold p at he
  rw [marginal_comp] at he
  exact he.trans (Preserves.refl (μ i))

namespace System

variable {S : System V E γ} {v : Filter ℕ}

private theorem stage_ext [Nonempty ι] (hd : Directed (· ⊆ ·) K)
    (hs : ∀ i, K i ⊆ A) (hc : ∀ x ∈ A, ∃ i, x ∈ K i)
    {p q : Distribution A}
    (he : ∀ i, marginal p (inclusion (hs i)) = marginal q (inclusion (hs i))) : p = q := by
  let L (i : ι) : Set A := {x | x.val ∈ K i}
  have hL : Directed (· ⊆ ·) L := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, fun _ e => hi e, fun _ e => hj e⟩
  apply ext_fin
  intro J
  obtain ⟨i, hi⟩ := covers_finite hL (fun x => hc x.val x.property) J
  let f (x : J) : K i := ⟨x.val.val, hi x.property⟩
  have eq := congrArg (fun a => marginal a f) (he i)
  rw [marginal_comp, marginal_comp] at eq
  exact eq

theorem limit [Nonempty ι] (h : Projective K μ)
    (hd : Directed (· ⊆ ·) K) (hs : ∀ i, K i ⊆ A) (hc : ∀ x ∈ A, ∃ i, x ∈ K i)
    (ha : S.admissible A) (hg : ∀ i, S.Good v (K i) (μ i)) :
    ∃ ν : Distribution A, S.Good v A ν ∧ ∀ i, Preserves (hs i) (μ i) ν := by
  classical
  obtain ⟨ν, hn⟩ := h.on_subset hd hs hc
  refine ⟨ν, ⟨ha, ?_, ?_⟩, hn⟩
  · intro a
    apply stage_ext hd hs hc
    intro i
    have eq : marginal (ν.map (S.act A a)) (inclusion (hs i)) =
        (marginal ν (inclusion (hs i))).map (S.act (K i) a) := by
      apply ProbabilityMeasure.toMeasure_injective
      unfold marginal
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map (cut_measurable _) (S.measurable _ ha a),
        Measure.map_map (S.measurable _ (hg i).1 a) (cut_measurable _)]
      exact congrArg (fun f => (ν : Measure (A → Bool)).map f)
        (funext (S.commutes (hg i).1 ha (hs i) a))
    rw [eq, show marginal ν (inclusion (hs i)) = μ i from hn i, (hg i).2.1]
  · intro H hH J
    let L (i : ι) : Set (S.active A) := {e | S.owner e.val ∈ K i}
    have hL : Directed (· ⊆ ·) L := by
      intro i j
      obtain ⟨k, hi, hj⟩ := hd i j
      exact ⟨k, fun _ e => hi e, fun _ e => hj e⟩
    obtain ⟨i, hi⟩ := covers_finite hL (fun e => hc _ e.property) J
    let f (e : J) : S.active (K i) := ⟨e.val.val, hi e.property⟩
    have hr := (hg i).2.2 H hH (J.attach.image f)
    rw [← show marginal ν (inclusion (hs i)) = μ i from hn i] at hr
    filter_upwards [ae_of_ae_map (cut_measurable (inclusion (hs i))).aemeasurable hr] with x hx
    intro b
    obtain ⟨n, h₁, h₂, h₃⟩ := hx b
    refine ⟨n, h₁, h₂, ?_⟩
    intro e he
    let d : J := ⟨e, he⟩
    exact (S.factors (hg i).1 ha (hs i) e.val (hi he) n x).mp
      (h₃ (f d) (Finset.mem_image_of_mem f (Finset.mem_attach J d)))

end System

end Idempotent_Ultrafilters.Law.Cube
