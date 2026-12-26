module

public import Idempotent_Ultrafilters.LawCubeSuccessor
public import Idempotent_Ultrafilters.ProjectiveCube

/-!
# Transporting the invariant joint law to the enlarged set of coordinates

One old equation or one new equation must suffice for each equation in
the enlarged set. A finite list in the target then needs only finite lists
of each kind in the source.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace Idempotent_Ultrafilters.Law.Cube

variable {O G V E F γ : Type*} {π : ProbabilityMeasure (Pair O G)}
    {j : Pair O G → V → Bool} {ν : ProbabilityMeasure (O → Bool)}

theorem marginal_join (hm : Measurable j) (he : Extends ν π)
    {u : O → V} (h : ∀ z, cut u (j z) = z.1) : marginal (π.map j) u = ν := by
  unfold marginal
  rw [map_map π (cut_measurable _) hm, show cut u ∘ j = Prod.fst from funext h]
  exact he

theorem invariant_join (hm : Measurable j) {T : Pair O G → Pair O G}
    {S : (V → Bool) → V → Bool} (ht : Measurable T) (hs : Measurable S)
    (hv : π.map T = π) (h : ∀ z, S (j z) = j (T z)) :
    (π.map j).map S = π.map j := by
  rw [map_map π hs hm, show S ∘ j = j ∘ T from funext h, ← map_map π hm ht, hv]

theorem recurs_measurable {Q : F → ℕ → Set (V → Bool)}
    (hq : ∀ f n, MeasurableSet (Q f n)) (H : Set ℕ) (L : Finset F) :
    MeasurableSet {x | ∀ b : ℕ, ∃ n ∈ H, b < n ∧ ∀ f ∈ L, x ∈ Q f n} := by
  have e : {x | ∀ b : ℕ, ∃ n ∈ H, b < n ∧ ∀ f ∈ L, x ∈ Q f n} =
      ⋂ b : ℕ, ⋃ n : ℕ, {x : V → Bool | n ∈ H ∧ b < n} ∩ ⋂ f ∈ L, Q f n := by
    ext; simp [and_assoc]
  rw [e]
  exact MeasurableSet.iInter fun b => MeasurableSet.iUnion fun n =>
    (MeasurableSet.const _).inter (MeasurableSet.biInter L.countable_toSet fun f _ => hq f n)

theorem recurs_join (hm : Measurable j) {v : Filter ℕ}
    {P : E → ℕ → Set (O → Bool)} {θ : G → ℕ → (O → Bool) → Bool}
    {Q : F → ℕ → Set (V → Bool)} (hq : ∀ f n, MeasurableSet (Q f n))
    (hr : ∀ H ∈ v, ∀ (A : Finset E) (B : Finset G),
        ∀ᵐ z ∂(π : Measure (Pair O G)),
          ∀ b : ℕ, ∃ n ∈ H, b < n ∧ (∀ e ∈ A, z.1 ∈ P e n) ∧
            ∀ g ∈ B, θ g n z.1 = z.2 g)
    (h : ∀ f, (∃ e, ∀ n z, z.1 ∈ P e n → j z ∈ Q f n) ∨
      (∃ g, ∀ n z, θ g n z.1 = z.2 g → j z ∈ Q f n)) :
    Recurs (π.map j) v Q := by
  classical
  intro H hH L
  have pick (f : F) : ∃ i : E ⊕ G, ∀ n z,
      (Sum.elim (fun e => z.1 ∈ P e n) (fun g => θ g n z.1 = z.2 g) i) → j z ∈ Q f n := by
    rcases h f with ⟨e, he⟩|⟨g, hg⟩
    · exact ⟨.inl e, he⟩
    · exact ⟨.inr g, hg⟩
  choose i hi using pick
  let A : Finset E := L.biUnion fun f => Sum.elim (fun e => {e}) (fun _ => ∅) (i f)
  let B : Finset G := L.biUnion fun f => Sum.elim (fun _ => ∅) (fun g => {g}) (i f)
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable (recurs_measurable hq H L)]
  filter_upwards [hr H hH A B] with z hz
  intro b
  obtain ⟨n,hn,hb,hA,hB⟩ := hz b
  refine ⟨n,hn,hb,fun f hf => hi f n z ?_⟩
  cases hif : i f with
  | inl e =>
    exact hA e (Finset.mem_biUnion.mpr ⟨f,hf,by simp [hif]⟩)
  | inr g =>
    exact hB g (Finset.mem_biUnion.mpr ⟨f,hf,by simp [hif]⟩)

end Idempotent_Ultrafilters.Law.Cube
