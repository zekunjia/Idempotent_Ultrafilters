module

public import Idempotent_Ultrafilters.RelProfileReflect
public import Idempotent_Ultrafilters.CompareNames
public import Idempotent_Ultrafilters.RelProfileMeasure

/-! # External couplings of samples force internal profile hits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open Law MeasureTheory
open scoped symmDiff

variable {K : Bool → V} {A X D : Set ℕ} {F : Tests} {σ : ℕ → Words.Word}
    {ν : Measure Sample} {J : Mixed.Family}

/-- Either sign is allowed. An external point qualifies when each of
its finite approximations is witnessed by an internal core member. -/
def event (M : Set V) (K : Bool → V) (σ : ℕ → Words.Word) (F : Tests) : Set Sample :=
  {s | ∃ b, Adherent M K b (σ ⁻¹' support s.1) (agreement F s)}

theorem hit_of_pair (h : TransitiveZF M) (hc : InternalChoice M)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b)
    (ma : A ∈ reals M) (mx : X ∈ reals M) (inj : Function.Injective σ)
    {s t : Sample} (hs : s ∈ event M K σ F) (ht : t ∈ event M K σ F)
    (pair : Law.Paired F (σ '' A) X s t) : Hit M K A X := by
  obtain ⟨b,hb⟩ := hs
  obtain ⟨c,hd⟩ := ht
  apply reflect_pair h hc wk cl ma mx hb hd
  · rw [← preimage_symmDiff,← pair.1,preimage_image_eq _ inj]
  · intro i
    obtain ⟨m,hm,hx,pass⟩ := Diagonal.high (pair.2 (Finset.range (i+1))) i
    refine ⟨m,hm,hx,fun j hj => ?_⟩
    simpa only [agreement_cell] using pass j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem half_of_couplings (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hj : EndpointIdeal M J) (hd : D ∈ reals M) (hi : D.Infinite)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b) (hs : Sound M K J)
    (inj : Function.Injective σ) (law : ∀ A ∈ reals M, ∀ X ∈ reals M,
      X ⊆ D → X.Infinite → Coupled ν (Law.Paired F (σ '' A) X))
    {L : Set Sample} (ml : MeasurableSet L) (sub : L ⊆ event M K σ F) :
    ν.real L ≤ 1 / 2 := by
  by_contra! large
  apply no_dense_hits h hm hc hj hd hi wk cl hs
  intro A ma X mx xd xi
  obtain ⟨s,es,t,et,pair⟩ := (law A ma X mx xd xi).same_set ml large
  exact hit_of_pair h hc wk cl ma mx inj (sub es) (sub et) pair

theorem event_measurable (M : Set V) (K : Bool → V) (σ : ℕ → Words.Word)
    (hf : ∀ i m, Measurable (fun s => F i s m)) : MeasurableSet (event M K σ F) := by
  apply measurableSet_setOfPred.mpr
  exact Measurable.exists fun b => measurableSet_setOfPred.mp (adherent_measurable M K b σ hf)

/-- No probability law paired on all internal subreservoirs can put
more than half its mass on the external closures of sound signed cores. -/
theorem half (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hj : EndpointIdeal M J) (hd : D ∈ reals M) (hi : D.Infinite)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b) (hs : Sound M K J)
    (inj : Function.Injective σ) (hf : ∀ i m, Measurable (fun s => F i s m))
    (law : ∀ A ∈ reals M, ∀ X ∈ reals M,
      X ⊆ D → X.Infinite → Coupled ν (Law.Paired F (σ '' A) X)) :
    ν.real (event M K σ F) ≤ 1 / 2 :=
  half_of_couplings h hm hc hj hd hi wk cl hs inj law (event_measurable M K σ hf) Subset.rfl

end Profile

end Idempotent_Ultrafilters.Universe.Rel
