module

public import Idempotent_Ultrafilters.LawDemands

/-!
# Invariant extension of a profile law by a binary block

The symmetry group is abelian of exponent two. Its finitely generated
subgroups are finite. To solve a finite list of demands we choose the
least witness that also works for all relevant translates of the old
sample. This selector is measurable and invariant under the specified
symmetries. The graph law therefore satisfies the finite conditions.
Compactness removes the finite restrictions.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace Idempotent_Ultrafilters.Law

variable {X G κ γ : Type*} [MeasurableSpace X]

/-- Choose the least natural witness, or zero when there is no witness. -/
theorem selector (p : X → ℕ → Prop) (h : ∀ n, MeasurableSet {x | p x n}) :
    ∃ f : X → ℕ, Measurable f ∧
      (∀ x, (∃ n, p x n) → p x (f x)) ∧
      (∀ x y, (∀ n, p x n ↔ p y n) → f x = f y) := by
  classical
  let q := fun x n => p x n ∨ ¬ ∃ i, p x i
  have he (x : X) : ∃ n, q x n := by
    by_cases hx : ∃ n, p x n
    · obtain ⟨n,hn⟩ := hx
      exact ⟨n,.inl hn⟩
    · exact ⟨0,.inr hx⟩
  have hm (n : ℕ) : MeasurableSet {x | q x n} := by
    change MeasurableSet ({x | p x n} ∪ {x | ∃ i, p x i}ᶜ)
    rw [ofPred_exists]
    exact (h n).union (MeasurableSet.iUnion h).compl
  refine ⟨_, measurable_find he hm, fun x hx => (Nat.find_spec (he x)).resolve_right
    (not_not.mpr hx), ?_⟩
  intro x y hxy
  have eq (n : ℕ) : q x n ↔ q y n := by simp only [q, hxy]
  exact le_antisymm (Nat.find_min' (he x) ((eq _).mpr (Nat.find_spec (he y))))
    (Nat.find_min' (he y) ((eq _).mp (Nat.find_spec (he x))))

variable [AddCommGroup γ]

theorem finite_orbit (h₂ : ∀ a : γ, a + a = 0) (A : Finset γ) :
    ∃ F : Finset γ, 0 ∈ F ∧ ∀ a ∈ A, ∀ b ∈ F, b + a ∈ F := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨F,h0,hF⟩ := ih
    refine ⟨F ∪ F.image (· + a), Finset.mem_union_left _ h0, ?_⟩
    intro g hg b hb
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rcases Finset.mem_union.mp hb with hb|hb
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        rw [add_assoc, h₂, add_zero]
        exact Finset.mem_union_left _ hc
    · rcases Finset.mem_union.mp hb with hb|hb
      · exact Finset.mem_union_left _ (hF g hg b hb)
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        rw [add_right_comm]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hF g hg c hc))

def act (T : γ → X → X) (σ : γ → G → G) (a : γ) (z : X × (G → Bool)) :
    X × (G → Bool) := (T a z.1, fun g => z.2 (σ a g))

/-- Recurrence for a finite collection of old events and their translates.
It only quantifies over the old law; no joint law is assumed. -/
def Recurrent (ν : ProbabilityMeasure X) (T : γ → X → X) (d : κ → Demand X G) : Prop :=
  ∀ (J : Finset κ) (F : Finset γ), ∀ᵐ x ∂(ν : Measure X),
    ∃ n, ∀ i ∈ J, ∀ b ∈ F, T b x ∈ (d i).allowed n

variable {ν : ProbabilityMeasure X} {T : γ → X → X}
    {d : κ → Demand X G}

theorem common_witness (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hm : ∀ a, Measurable (T a)) (hr : Recurrent ν T d)
    (J : Finset κ) (A : Finset γ) :
    ∃ f : X → ℕ, Measurable f ∧
      (∀ᵐ x ∂(ν : Measure X), ∀ i ∈ J, x ∈ (d i).allowed (f x)) ∧
      (∀ a ∈ A, ∀ x, f (T a x) = f x) := by
  obtain ⟨F,hz,hF⟩ := finite_orbit h₂ A
  let p := fun x n => ∀ i ∈ J, ∀ b ∈ F, T b x ∈ (d i).allowed n
  have hp (n : ℕ) : MeasurableSet {x | p x n} := by
    have e : {x | p x n} =
        ⋂ i ∈ J, ⋂ b ∈ F, T b ⁻¹' (d i).allowed n := by ext; simp [p]
    rw [e]
    exact MeasurableSet.biInter J.countable_toSet fun i _ =>
      MeasurableSet.biInter F.countable_toSet fun b _ => hm b ((d i).borel n)
  obtain ⟨f,hf,hw,hi⟩ := selector p hp
  refine ⟨f, hf, ?_, fun a ha x => hi _ _ (fun n => ?_)⟩
  · filter_upwards [hr J F] with x hx
    intro i hi
    simpa only [h0] using hw x hx i hi 0 hz
  · constructor
    · intro h i hi b hb
      have e := h i hi (b+a) (hF a ha b hb)
      rw [← hadd, add_assoc, h₂, add_zero] at e
      exact e
    · intro h i hi b hb
      rw [← hadd]
      exact h i hi (b+a) (hF a ha b hb)

omit [AddCommGroup γ] in
theorem graph_law (ν : ProbabilityMeasure X) (y : X → G → Bool) (hy : Measurable y) :
    Extends ν (ν.map fun x => (x, y x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hj : Measurable (fun x => (x,y x)) := measurable_id.prodMk hy
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst hj]
  exact Measure.map_id

omit [AddCommGroup γ] in
theorem graph_invariant (y : X → G → Bool) (hy : Measurable y)
    {a : γ} {σ : γ → G → G} (ht : Measurable (T a))
    (hv : ν.map (T a) = ν) (he : ∀ x g, y (T a x) g = y x (σ a g)) :
    (ν.map fun x => (x, y x)).map (act T σ a) = ν.map fun x => (x, y x) := by
  let j := fun x => (x,y x)
  have hj : Measurable j := measurable_id.prodMk hy
  have hg : Measurable (act T σ a) :=
    (ht.comp measurable_fst).prodMk (Measurable.of_eval fun g =>
      (measurable_pi_apply (σ a g)).comp measurable_snd)
  have eq : (act T σ a) ∘ j = j ∘ T a := by
    funext x
    exact Prod.ext rfl (funext fun g => (he x g).symm)
  have hv' : (ν : Measure X).map (T a) = ν := congrArg ProbabilityMeasure.toMeasure hv
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hg hj, eq, ← Measure.map_map hj ht, hv']

variable {θ : G → ℕ → X → Bool} {σ : γ → G → G}

theorem finite_successor (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (ht : ∀ a, Measurable (T a)) (hv : ∀ a, ν.map (T a) = ν)
    (hm : ∀ g n, Measurable (θ g n))
    (he : ∀ a g n x, θ g n (T a x) = θ (σ a g) n x)
    (hr : Recurrent ν T d) (J : Finset κ) (A : Finset γ) :
    ∃ π : Joint X (G → Bool), Extends ν π ∧
      (∀ i ∈ J, ∀ᵐ z ∂(π : Measure (X × (G → Bool))), (d i).Meets θ z) ∧
      (∀ a ∈ A, π.map (act T σ a) = π) := by
  obtain ⟨f,hf,hw,hi⟩ := common_witness h₂ h0 hadd ht hr J A
  let y := fun x g => θ g (f x) x
  have hy : Measurable y := by
    apply Measurable.of_eval
    intro g
    have m : Measurable (fun z : X × ℕ => θ g z.2 z.1) :=
      measurable_from_prod_countable_left (fun n => hm g n)
    exact m.comp (measurable_id.prodMk hf)
  refine ⟨ν.map fun x => (x,y x), graph_law ν y hy, ?_, ?_⟩
  · intro i hi
    have hj : Measurable (fun x => (x,y x)) := measurable_id.prodMk hy
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff hj.aemeasurable ((d i).meets_measurable hm)]
    filter_upwards [hw] with x hx
    exact ⟨f x,hx i hi,fun _ => rfl⟩
  · intro a ha
    apply graph_invariant y hy (ht a) (hv a)
    intro x g
    simp only [y, hi a ha x, he]

/-- An invariant extension meeting every demand. The candidate witness
for each demand may depend on the resulting joint sample. -/
theorem successor [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [BorelSpace X] [Countable G] (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (ht : ∀ a, Continuous (T a)) (hv : ∀ a, ν.map (T a) = ν)
    (hm : ∀ g n, Measurable (θ g n))
    (he : ∀ a g n x, θ g n (T a x) = θ (σ a g) n x)
    (hr : Recurrent ν T d) :
    ∃ π : Joint X (G → Bool), Extends ν π ∧
      (∀ i, ∀ᵐ z ∂(π : Measure (X × (G → Bool))), (d i).Meets θ z) ∧
      (∀ a, π.map (act T σ a) = π) := by
  have hs (a : γ) : Continuous (act T σ a) :=
    ((ht a).comp continuous_fst).prodMk (continuous_pi fun g =>
      (continuous_apply (σ a g)).comp continuous_snd)
  exact extend_block d hm hs
    (finite_successor h₂ h0 hadd (fun a => (ht a).measurable) hv hm he hr)

end Idempotent_Ultrafilters.Law
