module

public import Idempotent_Ultrafilters.LawExtension

/-!
# Adding a countable block of bits

Each demand asks for some natural number meeting a Borel condition on old
coordinates and agreeing with all the specified new coordinates at once.
Failure decomposes into mixed rectangles indexed by the finite patterns.
Finite simultaneous satisfiability therefore implies full satisfiability.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace Idempotent_Ultrafilters.Law

variable {X G κ γ : Type*} [MeasurableSpace X]

/-- The old event at a candidate witness and the coordinates that must
agree with the tests at that witness. -/
structure Demand (X G : Type*) [MeasurableSpace X] where
  allowed : ℕ → Set X
  borel : ∀ n, MeasurableSet (allowed n)
  coords : Finset G

namespace Demand

abbrev Pattern (d : Demand X G) := ↥d.coords → Bool

def cylinder (d : Demand X G) (b : d.Pattern) : Set (G → Bool) :=
  {y | ∀ g : ↥d.coords, y g.val = b g}

theorem clopen (d : Demand X G) (b : d.Pattern) : IsClopen (d.cylinder b) := by
  let f : (G → Bool) → d.Pattern := fun y g => y g.val
  have hc : Continuous f := continuous_pi fun g => continuous_apply _
  have e : d.cylinder b = f ⁻¹' {b} := by
    ext y
    exact ⟨fun h => funext h, fun h g => congrFun (show f y = b from h) g⟩
  rw [e]
  exact (isClopen_discrete _).preimage hc

variable (d : Demand X G) (θ : G → ℕ → X → Bool)

def Meets (z : X × (G → Bool)) : Prop :=
  ∃ n, z.1 ∈ d.allowed n ∧ ∀ g : ↥d.coords, θ g.val n z.1 = z.2 g.val

def bad (b : d.Pattern) : Set X :=
  {x | ¬ ∃ n, x ∈ d.allowed n ∧ ∀ g : ↥d.coords, θ g.val n x = b g}

variable {θ}

theorem bad_measurable (hm : ∀ g n, Measurable (θ g n)) (b : d.Pattern) :
    MeasurableSet (d.bad θ b) := by
  change MeasurableSet {x | ∃ n, x ∈ d.allowed n ∧ ∀ g : ↥d.coords, θ g.val n x = b g}ᶜ
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iUnion fun n => (d.borel n).inter
    (MeasurableSet.iInter fun g => (hm g.val n) (measurableSet_singleton (b g)))).compl

theorem meets_measurable (hm : ∀ g n, Measurable (θ g n)) :
    MeasurableSet {z | d.Meets θ z} := by
  unfold Meets
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  exact MeasurableSet.iUnion fun n => (measurable_fst (d.borel n)).inter
    (MeasurableSet.iInter fun g =>
      measurableSet_eq_fun ((hm g.val n).comp measurable_fst)
        ((measurable_pi_apply g.val).comp measurable_snd))

theorem meets_iff (π : Joint X (G → Bool)) :
    (∀ᵐ z ∂(π : Measure (X × (G → Bool))), d.Meets θ z) ↔
      ∀ b : d.Pattern, (π : Measure (X × (G → Bool))) (d.bad θ b ×ˢ d.cylinder b) = 0 := by
  constructor
  · intro h b
    refine measure_mono_null ?_ (ae_iff.mp h)
    rintro z ⟨hb,hc⟩ ⟨n, hn, ht⟩
    exact hb ⟨n, hn, fun g => (ht g).trans (hc g)⟩
  · intro h
    have ha : ∀ᵐ z ∂(π : Measure (X × (G → Bool))),
        ∀ b : d.Pattern, z ∉ d.bad θ b ×ˢ d.cylinder b := by
      apply ae_all_iff.mpr
      intro b
      exact ae_iff.mpr (by simpa only [not_not] using! h b)
    filter_upwards [ha] with z hz
    by_contra he
    exact hz (fun g => z.2 g.val) ⟨he, fun _ => rfl⟩

end Demand

variable [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [Countable G] {θ : G → ℕ → X → Bool} {ν : ProbabilityMeasure X}

/-- The compactness step for actual countable blocks of binary coordinates.
There can be arbitrarily many demands and symmetries. -/
theorem extend_block (d : κ → Demand X G)
    (hm : ∀ g n, Measurable (θ g n))
    {S : γ → X × (G → Bool) → X × (G → Bool)} (hs : ∀ a, Continuous (S a))
    (h : ∀ (J : Finset κ) (A : Finset γ), ∃ π : Joint X (G → Bool), Extends ν π ∧
      (∀ i ∈ J, ∀ᵐ z ∂(π : Measure (X × (G → Bool))), (d i).Meets θ z) ∧
      (∀ a ∈ A, π.map (S a) = π)) :
    ∃ π : Joint X (G → Bool), Extends ν π ∧
      (∀ i, ∀ᵐ z ∂(π : Measure (X × (G → Bool))), (d i).Meets θ z) ∧
      (∀ a, π.map (S a) = π) := by
  classical
  let I := Σ i : κ, (d i).Pattern
  let B := fun z : I => (d z.1).bad θ z.2
  let K := fun z : I => (d z.1).cylinder z.2
  have hb (i : I) : MeasurableSet (B i) := (d i.1).bad_measurable hm i.2
  have hk (i : I) : IsOpen (K i) := ((d i.1).clopen i.2).2
  have finite (J : Finset I) (A : Finset γ) :
      ∃ π : Joint X (G → Bool), Extends ν π ∧
        (∀ i ∈ J, (π : Measure (X × (G → Bool))) (B i ×ˢ K i) = 0) ∧
        (∀ a ∈ A, π.map (S a) = π) := by
    obtain ⟨π, he, hn, hi⟩ := h (J.image Sigma.fst) A
    exact ⟨π, he, fun i hJ =>
      ((d i.1).meets_iff π).mp (hn i.1 (Finset.mem_image_of_mem _ hJ)) i.2, hi⟩
  obtain ⟨π, he, hn, hi⟩ := simultaneous hb hk hs finite
  exact ⟨π, he, fun i => ((d i).meets_iff π).mpr fun b => hn ⟨i,b⟩, hi⟩

end Idempotent_Ultrafilters.Law
