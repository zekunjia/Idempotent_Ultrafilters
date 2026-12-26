module

public import Idempotent_Ultrafilters.PureSpacing

/-! # Diagonal sets from selection for internal numerical maps -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set
open scoped Classical

variable {M : Set V} {w : Mixed.Family}

/-- A uniform version for a definable row relation. Neither choice nor a
code for the entire ultrafilter is needed. -/
theorem diagonal_test (h : TransitiveZF M) (hs : SelectiveOn M w)
    {R : ℕ → ℕ → Prop} (hr : Diagonal.BinaryTest M R)
    (hw : ∀ i, {j | R i j} ∈ w) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ j ∈ A, i < j → R i j := by
  let P (j i : ℕ) := j = i ∨ ¬ R i j
  have ht : Diagonal.BinaryTest M P := fun hj hi =>
    ((hj.eq hi).congr fun _ _ => nat_inj.eq_iff).or (hr hi hj).neg
  have he (j : ℕ) : ∃ i, P j i := ⟨j,Or.inl rfl⟩
  let f := Diagonal.pick he
  have hf : Unary M f := fun hj => Diagonal.least h ht he hj
  obtain ⟨A,ha,hcase⟩ := hs.2 f (Unary.graph_mem hf h)
  rcases hcase with ⟨i,hi⟩ | hinj
  · exfalso
    apply hs.1.free i
    apply hs.1.upward (hs.1.inter ha (hw i)) (Two.finite_real h (finite_singleton i))
    rintro j ⟨hj,hrj⟩
    have e : P j i := hi j hj ▸ (show P j (f j) from Diagonal.pick_spec he j)
    exact e.resolve_right fun hnot => hnot hrj
  obtain ⟨C,hc,hsep⟩ := spacing h hs hf ha hinj
  refine ⟨C,hc,fun i hi j hj hij => ?_⟩
  by_contra hbad
  exact @Nat.find_min (P j) (fun _ => Classical.propDecidable _)
    (he j) i (hsep i hi j hj hij) (Or.inr hbad)

theorem diagonal (h : TransitiveZF M) (hs : SelectiveOn M w)
    {B : ℕ → Set ℕ} (hb : omegaGraph (fun i => real (B i)) ∈ M) (hw : ∀ i, B i ∈ w) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ j ∈ A, i < j → j ∈ B i := by
  apply diagonal_test h hs (R := fun i j => j ∈ B i) _ hw
  intro k i j hi hj
  have b : RealTerm M fun v => B (i v) := Diagonal.term h hb hi
  exact FilterTest.digit hj b

end Idempotent_Ultrafilters.Universe.Pure
