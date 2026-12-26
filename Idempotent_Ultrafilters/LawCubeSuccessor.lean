module

public import Idempotent_Ultrafilters.LawCubeMixed
public import Idempotent_Ultrafilters.LawRecurrence

/-!
# Invariant extension by arbitrarily many binary coordinates

A finite subsystem is met by a graph law on the entire old and new
blocks. A single ultrafilter on finite subsystems gives a consistent
limit on every finite set of coordinates. The marginal stays fixed;
this is what permits Borel, rather than merely clopen, old tests.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace Idempotent_Ultrafilters.Law

variable {O G κ γ E : Type*} {ν : ProbabilityMeasure (O → Bool)}
    {θ : G → ℕ → (O → Bool) → Bool}

theorem Cube.extend_block (d : κ → Demand (O → Bool) G)
    (hm : ∀ g n, Measurable (θ g n))
    {S : γ → Cube.Pair O G → Cube.Pair O G}
    (hc : ∀ a, Continuous (S a)) (hs : ∀ a, Measurable (S a))
    (h : ∀ (J : Finset κ) (A : Finset γ), ∃ π : ProbabilityMeasure (Cube.Pair O G),
      Extends ν π ∧ (∀ i ∈ J, ∀ᵐ z ∂(π : Measure (Cube.Pair O G)), (d i).Meets θ z) ∧
      (∀ a ∈ A, π.map (S a) = π)) :
    ∃ π : ProbabilityMeasure (Cube.Pair O G), Extends ν π ∧
      (∀ i, ∀ᵐ z ∂(π : Measure (Cube.Pair O G)), (d i).Meets θ z) ∧
      (∀ a, π.map (S a) = π) := by
  classical
  choose P he hn hi using fun z : Finset κ × Finset γ => h z.1 z.2
  let W := Ultrafilter.of (atTop : Filter (Finset κ × Finset γ))
  obtain ⟨π,hπ⟩ := Cube.joint_limit W P
  have le : W.toFilter ≤ atTop := Ultrafilter.of_le _
  have he' := Eventually.of_forall (f := W.toFilter) he
  refine ⟨π,hπ.marginal he',fun i => ((d i).meets_iff π).mpr fun b => ?_,fun a => ?_⟩
  · apply hπ.null_mixed he' ((d i).bad_measurable hm b) ((d i).clopen b)
    filter_upwards [(eventually_ge_atTop (({i} : Finset κ),(∅ : Finset γ))).filter_mono le]
      with z hz
    exact ((d i).meets_iff (P z)).mp (hn z i (hz.1 (Finset.mem_singleton_self i))) b
  · apply hπ.invariant (hc a) (hs a)
    filter_upwards [(eventually_ge_atTop ((∅ : Finset κ),({a} : Finset γ))).filter_mono le]
      with z hz
    exact hi z a (hz.2 (Finset.mem_singleton_self a))

variable [AddCommGroup γ] {T : γ → (O → Bool) → O → Bool} {σ : γ → G → G}

theorem Cube.successor {d : κ → Demand (O → Bool) G}
    (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (ht : ∀ a, Measurable (T a)) (htc : ∀ a, Continuous (T a))
    (hv : ∀ a, ν.map (T a) = ν)
    (hm : ∀ g n, Measurable (θ g n))
    (he : ∀ a g n x, θ g n (T a x) = θ (σ a g) n x)
    (hr : Recurrent ν T d) :
    ∃ π : Joint (O → Bool) (G → Bool), Extends ν π ∧
      (∀ i, ∀ᵐ z ∂(π : Measure (Cube.Pair O G)), (d i).Meets θ z) ∧
      (∀ a, π.map (act T σ a) = π) := by
  have hc (a : γ) : Continuous (act T σ a) :=
    ((htc a).comp continuous_fst).prodMk (continuous_pi fun g =>
      (continuous_apply (σ a g)).comp continuous_snd)
  have hs (a : γ) : Measurable (act T σ a) :=
    ((ht a).comp measurable_fst).prodMk (Measurable.of_eval fun g =>
      (measurable_pi_apply (σ a g)).comp measurable_snd)
  exact Cube.extend_block d hm hc hs (finite_successor h₂ h0 hadd ht hv hm he hr)

/-- An invariant successor law with the full recurrence conclusion, with
no countability or metrizability hypothesis on either block of coordinates. -/
theorem cube_successor {v : Filter ℕ} {P : E → ℕ → Set (O → Bool)} {ρ : γ → E → E}
    (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (ht : ∀ a, Measurable (T a)) (htc : ∀ a, Continuous (T a))
    (hv : ∀ a, ν.map (T a) = ν)
    (hp : ∀ e n, MeasurableSet (P e n)) (hr : Recurs ν v P)
    (hP : ∀ a e n x, T a x ∈ P e n ↔ x ∈ P (ρ a e) n)
    (hm : ∀ g n, Measurable (θ g n))
    (he : ∀ a g n x, θ g n (T a x) = θ (σ a g) n x) :
    ∃ π : Joint (O → Bool) (G → Bool), Extends ν π ∧
      (∀ a, π.map (act T σ a) = π) ∧
      (∀ H ∈ v, ∀ (A : Finset E) (B : Finset G),
        ∀ᵐ z ∂(π : Measure ((O → Bool) × (G → Bool))),
          ∀ b : ℕ, ∃ n ∈ H, b < n ∧ (∀ e ∈ A, z.1 ∈ P e n) ∧
            ∀ g ∈ B, θ g n z.1 = z.2 g) := by
  obtain ⟨π,hπ,hs,hi⟩ := Cube.successor h₂ h0 hadd ht htc hv hm he
    (recurrent_of_recurs hp hr hP)
  refine ⟨π,hπ,hi,fun H hH A B => ae_all_iff.mpr fun b => ?_⟩
  filter_upwards [hs ⟨H,hH,b,A,B⟩] with z hz
  obtain ⟨n,⟨hn,hb,hA⟩,hB⟩ := hz
  exact ⟨n,hn,hb,hA,fun g hg => hB ⟨g,hg⟩⟩

end Idempotent_Ultrafilters.Law
