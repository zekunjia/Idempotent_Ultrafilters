module

public import Idempotent_Ultrafilters.MassLedgerProjection
public import Idempotent_Ultrafilters.MassLedgerLimit
public import Idempotent_Ultrafilters.MassLedgerDigits

/-! # Coded exchangeable couplings for any ground law of the signals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Indexing

variable {μ : ProbabilityMeasure (Signals N B)}

theorem fair (h : TransitiveZF N) (stat : Stationary h μ) (s : ℕ → Member B) :
    (marginal h μ s).map Prod.fst = Law.fair := by
  rw [marginal,Law.Cube.map_map μ measurable_fst (project_measurable h)]
  apply Law.fair_of_finite_shifts
  intro f hf
  let J := numbers '' {i | f i = true}
  have hj : J ∈ reals N := Two.finite_real h (hf.image numbers)
  have eq (i : Word) : Decidable.decide (nat (numbers i) ∈ real J) = f i := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,mem_real]
    exact numbers.injective.mem_set_image
  have mf : Measurable fun x : Word → Bool => fun i => x i ^^ f i :=
    Measurable.of_eval fun i => (measurable_of_countable (fun b : Bool => b ^^ f i)).comp
      (measurable_pi_apply i)
  have mp : Measurable (Prod.fst ∘ project h s) := measurable_fst.comp (project_measurable h)
  rw [Law.Cube.map_map μ mf mp]
  refine Eq.trans ?_ (congrArg (fun ν : ProbabilityMeasure (Signals N B) =>
    ν.map (Prod.fst ∘ project h s)) (stat (shift hj)))
  rw [Law.Cube.map_map _ mp (translate_measurable _ _)]
  exact congrArg (fun b => μ.map b) (funext fun y => funext fun i =>
    congrArg (fun t => y (.inl (numbers i)) ^^ t) (eq i).symm)

variable {M D₀ : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D₀ K} {h : TransitiveZF M}

/-- The law is prescribed before the listing, mask and infinite set.
Its only probability code is for clopens of the seed and answer array.
No approximation rows or couplings are part of the data. -/
theorem coupled (a : Indexing N B) (hm : M.Countable) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (hc' : InternalChoice N) (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
    (mb : B ∈ N) (ground : Ground N B μ) (stat : Stationary m.zf μ)
    (ret : a.Returns μ v) (coh : a.Coherent μ) :
    let W := (site h e.height).ext G
    ∀ (C : Listing) (s : ℕ → Member B), (∀ i, C.term i = a.term (s i)) →
      omegaGraph (fun i => (s i).val) ∈ W →
      let ν := marginal m.zf μ s
      ν.map Prod.fst = Law.fair ∧
      Dyadic.code (ν.map (Dyadic.sampleDigits (Dyadic.weave numbers))) ∈ reals W ∧
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ π : ProbabilityMeasure Triple, Coupling C ν.toMeasure (numbers ⁻¹' A) π ∧
          Meets C (numbers ⁻¹' A) π X ∧ Dyadic.code (π.map (tripleDigits numbers)) ∈ reals W := by
  intro W
  let q := a.circuit m.zf
  have w := (site h e.height).generic_extension h hg
  obtain ⟨_,p⟩ := ground.comparisons m.zf hc' (m.countable hm) mb q
  intro C s f ms ν
  refine ⟨fair m.zf stat s,?_,?_⟩
  · have c := ground.marginal_code m.zf mb (a.circuit m.zf) numbers s w (m.sub hg) ms
    rw [a.marginal_eq m.zf] at c
    exact c
  intro A ma X mx sub xi
  obtain ⟨_,π,_,tr,ev,t,ful,sw⟩ := Ledger.limit e h hc hg r m (m.sub hg) free mb q μ
    stat (a.recurs m.zf ret) p numbers s ms ma mx sub xi
  have d : (μ.map q.board).map (side (origin m.zf)) = μ.map (q.observe (origin m.zf)) :=
    Law.Cube.map_map _ (side_measurable _) q.board_measurable
  rw [d,(a.interprets m.zf f coh).graph C.measurable_tests,a.marginal_eq m.zf] at ful
  obtain ⟨u,b⟩ := ful.symmetric (a.consistent m.zf f coh) sw
  exact ⟨_,u,b,ground.triple_code m.zf mb q numbers s _ w (m.sub hg) ms tr ev t⟩

end Indexing

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
