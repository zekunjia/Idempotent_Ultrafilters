module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Directed unions of probability laws on Boolean cubes

The coordinate index can have arbitrary cardinality. We use the product
σ-algebra, not the Borel σ-algebra of an uncountable product. Each finite
projection is computed in a stage that contains its coordinates. Directedness
and consistency make this independent of the stage; the extension theorem
then supplies a probability with precisely those projections.
-/

@[expose] public section

open MeasureTheory Set

namespace Idempotent_Ultrafilters.Law.Cube

variable {V W U ι : Type*}

/-- Pull an assignment back along a coordinate map. -/
def cut (f : W → V) (x : V → Bool) : W → Bool := x ∘ f

theorem cut_measurable (f : W → V) : Measurable (cut f) :=
  .of_eval fun i => measurable_pi_apply (f i)

noncomputable def marginal (ν : ProbabilityMeasure (V → Bool)) (f : W → V) :
    ProbabilityMeasure (W → Bool) := ν.map (cut f)

theorem marginal_comp (ν : ProbabilityMeasure (V → Bool)) (f : W → V) (g : U → W) :
    marginal (marginal ν f) g = marginal ν (f ∘ g) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map (cut_measurable g) (cut_measurable f))

/-- The finite-dimensional distributions determine the full product law. -/
theorem ext_fin {ν ω : ProbabilityMeasure (V → Bool)}
    (h : ∀ J : Finset V, marginal ν (Subtype.val : J → V) =
      marginal ω (Subtype.val : J → V)) : ν = ω := by
  let P := fun J : Finset V => (marginal ω (Subtype.val : J → V) : Measure (J → Bool))
  have hp : IsProjectiveLimit (α := fun _ : V => Bool) (ν : Measure (V → Bool)) P :=
    fun J => congrArg (fun a : ProbabilityMeasure (J → Bool) => (a : Measure (J → Bool))) (h J)
  have hq : IsProjectiveLimit (α := fun _ : V => Bool) (ω : Measure (V → Bool)) P :=
    fun _ => rfl
  exact ProbabilityMeasure.toMeasure_injective (hp.unique hq)

/-- A family of coordinate subsets, not necessarily countable or strictly
increasing. Equal sets at different stages must have the same law. -/
def Projective (K : ι → Set V) (μ : ∀ i, ProbabilityMeasure (K i → Bool)) : Prop :=
  ∀ i j (h : K i ⊆ K j), marginal (μ j) (Set.inclusion h) = μ i

def Realizes (K : ι → Set V) (μ : ∀ i, ProbabilityMeasure (K i → Bool))
    (ν : ProbabilityMeasure (V → Bool)) : Prop :=
  ∀ i, marginal ν (Subtype.val : K i → V) = μ i

variable {K : ι → Set V} {μ : ∀ i, ProbabilityMeasure (K i → Bool)}
    {ν ω : ProbabilityMeasure (V → Bool)}

theorem covers_finite [Nonempty ι] (hd : Directed (· ⊆ ·) K)
    (hc : ∀ v, ∃ i, v ∈ K i) (J : Finset V) : ∃ i, (J : Set V) ⊆ K i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | @insert a J _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hc a
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, by rw [Finset.coe_insert]; exact insert_subset (hjk hj) (hi.trans hik)⟩

theorem Realizes.unique [Nonempty ι] (h : Realizes K μ ν) (h' : Realizes K μ ω)
    (hd : Directed (· ⊆ ·) K) (hc : ∀ v, ∃ i, v ∈ K i) : ν = ω := by
  apply ext_fin
  intro J
  obtain ⟨i, hi⟩ := covers_finite hd hc J
  have he := congrArg (fun p => marginal p (Set.inclusion hi)) ((h i).trans (h' i).symm)
  rw [marginal_comp, marginal_comp] at he
  exact he

private theorem Projective.agree (h : Projective K μ) (hd : Directed (· ⊆ ·) K)
    {A : Set V} {i j : ι} (hi : A ⊆ K i) (hj : A ⊆ K j) :
    marginal (μ i) (Set.inclusion hi) = marginal (μ j) (Set.inclusion hj) := by
  obtain ⟨k, hik, hjk⟩ := hd i j
  rw [← h i k hik, ← h j k hjk, marginal_comp, marginal_comp]
  rfl

private theorem of_finite (hp : ∀ J : Finset V, ∀ i (h : (J : Set V) ⊆ K i),
    marginal ν (Subtype.val : J → V) = marginal (μ i) (Set.inclusion h)) :
    Realizes K μ ν := by
  classical
  intro i
  apply ext_fin
  intro J
  let L := J.image (Subtype.val : K i → V)
  have hL : (L : Set V) ⊆ K i := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact a.property
  let f (a : J) : L := ⟨a.val.val, Finset.mem_image_of_mem _ a.property⟩
  have he := congrArg (fun p => marginal p f) (hp L i hL)
  rw [marginal_comp, marginal_comp] at he
  rw [marginal_comp]
  exact he

theorem Projective.limit [Nonempty ι] (h : Projective K μ)
    (hd : Directed (· ⊆ ·) K) (hc : ∀ v, ∃ i, v ∈ K i) :
    ∃! ν, Realizes K μ ν := by
  choose w hw using covers_finite hd hc
  let p (J : Finset V) := marginal (μ (w J)) (Set.inclusion (hw J))
  let P (J : Finset V) := (p J : Measure (J → Bool))
  have he (J : Finset V) (i) (hi : (J : Set V) ⊆ K i) :
      p J = marginal (μ i) (Set.inclusion hi) := h.agree hd (hw J) hi
  have hp : IsProjectiveMeasureFamily (α := fun _ : V => Bool) P := by
    intro I J e
    have hsub : (J : Set V) ⊆ K (w I) := (Finset.coe_subset.mpr e).trans (hw I)
    have eq : p J = marginal (p I) (Set.inclusion (Finset.coe_subset.mpr e)) := by
      rw [he J _ hsub]
      unfold p
      rw [marginal_comp]
      rfl
    exact congrArg (fun a : ProbabilityMeasure (J → Bool) => (a : Measure (J → Bool))) eq
  let ν : ProbabilityMeasure (V → Bool) := ⟨projectiveLimit P hp, inferInstance⟩
  have hν : Realizes K μ ν := by
    apply of_finite
    intro J i hi
    refine Eq.trans ?_ (he J i hi)
    exact ProbabilityMeasure.toMeasure_injective (isProjectiveLimit_projectiveLimit hp J)
  exact ⟨ν, hν, fun _ hω => hω.unique hν hd hc⟩

end Idempotent_Ultrafilters.Law.Cube
