module

public import Idempotent_Ultrafilters.SampleDiagramTest
public import Idempotent_Ultrafilters.SampleCompact

/-!
# Large compact cores from sample diagrams

The finite checks impose a deadline only on the request for that stage.
Order, compatibility and all readings are recovered on the union of the
finite stages.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Diagram

open ForcingName MeasureTheory Law Rel.Profile

variable {W : Set V} {d : Diagram} {A R : Set ℕ} {b : Bool}

theorem pass_of_checks {U : Set ℕ} {k : ℕ → ℕ} (p : ∀ n, d.Check b n (k n) A R U) :
    d.Pass b A R U := by
  refine ⟨fun n => ?_,fun i j => ?_,fun i j m => ?_⟩
  · obtain ⟨i,_,hi,req⟩ := (p n).1
    exact ⟨i,hi,req⟩
  · exact ((p (i+j+1)).2 i (by omega) j (by omega)).1
  · exact ((p (i+j+m+1)).2 i (by omega) j (by omega)).2 m (by omega)

theorem check_of_pass {U : Set ℕ} (p : d.Pass b A R U) {n k : ℕ}
    (req : ∃ i < k, i ∈ U ∧ d.request n i) : d.Check b n k A R U :=
  ⟨req,fun i _ j _ => ⟨p.2.1 i j,fun m _ => p.2.2 i j m⟩⟩

def events (d : Diagram) (u : Law.Sample → Set ℕ) (i j : ℕ) : Set Law.Sample :=
  {s | j ∈ u s ∧ d.request i j}

theorem compact (h : TransitiveZF W) (hc : InternalChoice W) (hd : d.Coded W)
    {μ : Measure Law.Sample} [IsProbabilityMeasure μ] {σ : ℕ → Words.Word}
    {F : Tests} {U : Law.Sample → Set ℕ}
    (hm : ∀ i j, MeasurableSet (d.events U i j))
    (hb : Diagonal.BinaryTest W (SampleBudget.Affordable μ (d.events U)))
    (pass : ∀ᵐ s ∂μ, ∃ b, d.Pass b (σ ⁻¹' support s.1) (agreement F s) (U s)) :
    ∃ L : Bool → V, (∀ b, L b ∈ W) ∧
      (∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W, Branch (L b) A R →
        ∃ v ∈ reals W, d.Pass b A R v) ∧
      ∀ n, 3 / 4 ≤ μ.real (treeEvent L σ F n) := by
  have hit (i) : ∀ᵐ s ∂μ, ∃ j, s ∈ d.events U i j := by
    filter_upwards [pass] with s hs
    obtain ⟨_,hp⟩ := hs
    exact hp.1 i
  have finite : ∀ᵐ s ∂μ, ∃ b, ∀ i n, (∃ j < n, s ∈ d.events U i j) →
      d.Check b i n (σ ⁻¹' support s.1) (agreement F s) (U s) := by
    filter_upwards [pass] with s hs
    obtain ⟨b,hp⟩ := hs
    exact ⟨b,fun _ _ req => check_of_pass hp req⟩
  obtain ⟨L,wl,inner,mass⟩ := sample_compact h hc (Q := d.Check)
    (fun _ hk => hd.local_test h hk) (fun k _ => d.finite_test k) hm hit hb finite
  refine ⟨L,wl,?_,mass⟩
  intro b A ma R mr br
  obtain ⟨_,_,v,mv,hv⟩ := inner b A ma R mr br
  exact ⟨v,mv,pass_of_checks hv⟩

end Idempotent_Ultrafilters.Universe.Sample.Diagram
