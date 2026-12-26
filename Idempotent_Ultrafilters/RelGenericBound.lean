module

public import Idempotent_Ultrafilters.RelGenericDense
public import Idempotent_Ultrafilters.RelProfileLaw

/-! # A half bound requiring couplings only on generic members -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open Law MeasureTheory Analytic Binary

variable {K : Bool → V} {F : Tests} {σ : ℕ → Words.Word}
    {ν : Measure Sample} {J : Mixed.Family} {G : Set (Reservoir M)}

/-- Genericity is used on the definable decision relation, not on the
measure or the coupling. The latter need not belong to the model. -/
theorem generic_half (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hj : EndpointIdeal M J) (hg : Generic G)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b) (hs : Sound M K J)
    (inj : Function.Injective σ) (hf : ∀ i m, Measurable (fun s => F i s m))
    (law : ∀ A ∈ reals M, ∀ X ∈ genericFamily G, Coupled ν (Law.Paired F (σ '' A) X)) :
    ν.real (event M K σ F) ≤ 1 / 2 := by
  by_contra! large
  have dj : Analytic.Internal M (Join K) := join_internal h wk
  let P (A Y : Set ℕ) := Projects M (Join K) A Y ∨ (high ⁻¹' Y) ∩ A ∈ J
  have d {l : ℕ} {a y : Env l → Set ℕ} (ha : RealTerm M a) (hy : RealTerm M y) :
      Definable M fun v => P (a v) (y v) :=
    (projects_def h dj ha hy).or (negative_def h hj ha hy)
  have e (A) (ma : A ∈ reals M) (X) (hx : X ∈ genericFamily G) :
      ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧ P A Y := by
    obtain ⟨s,es,t,et,pair⟩ := (law A ma X hx).same_set (event_measurable M K σ hf) large
    exact (hit_of_pair h hc wk cl ma ((hg.free h).subset hx) inj es et pair).decision h hj hs
  obtain ⟨D,md,di,ed⟩ := generic_dense h hg (P := P) d e
  exact no_analytic_witness h hm hc hj md di dj (join_closed h cl)
    (fun _ _ _ hy yi => join_sound h hj hs hy yi) ed

end Profile

end Idempotent_Ultrafilters.Universe.Rel
