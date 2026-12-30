module

public import Idempotent_Ultrafilters.LawSublistingLookup

/-! # Internal coupled laws for subterm-closed sequences

The full law and all its marginals come from the same system. Each
coupled law and its marginal have codes in the outer model whenever
the sequence of the individual ground codes belongs to that model.
No index map or uniqueness of Borel codes is assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter
open Law (Sample JointFinite)

variable {C L : Listing} {f : ℕ → ℕ} {ν : ProbabilityMeasure Sample}
    {π : ProbabilityMeasure Triple} {A : Mask} {X : Set ℕ}


namespace System

open Circuit Layout Collapse RelativeL

variable {W N : Set V} {K : V} {R : Set ℕ}

def Projected (W N : Set V) (R : Set ℕ) (L : Listing) (ν : ProbabilityMeasure Sample) :=
  ∀ (t : ℕ → Law.Term) (F : ℕ → External.Family),
    (∀ i, Ground.Coded N (t i) (F i)) →
    omegaGraph (fun i => real (Ground.domain (t i))) ∈ W →
    omegaGraph (fun i => Ground.labels (F i)) ∈ W →
    (∀ i n u, (t i).child n = some u → ∃ j, t j = u) →
    ∃ C : Listing, C.term = t ∧ ∃ μ : ProbabilityMeasure Sample,
      μ.map Prod.fst = Law.fair ∧
      Dyadic.code (μ.map (Dyadic.sampleDigits (Dyadic.weave numbers))) ∈ reals W ∧
      (∃ f, MapCode W f ∧ ∀ i, t i = L.term (f i)) ∧
      (∀ f, (∀ i, t i = L.term (f i)) → μ = ν.map (Reindex.pull f)) ∧
      ∀ B ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ ρ : ProbabilityMeasure Triple, Coupling C μ.toMeasure (numbers ⁻¹' B) ρ ∧
          Meets C (numbers ⁻¹' B) ρ X ∧ Dyadic.code (ρ.map (tripleDigits numbers)) ∈ reals W

theorem TestLaw.projected_of_locator (law : TestLaw W N K R L ν)
    (w : TransitiveZF W) (wc : InternalChoice W)
    (locate : ∀ {t : ℕ → Law.Term} {F : ℕ → External.Family},
      (∀ i, Ground.Coded N (t i) (F i)) →
      omegaGraph (fun n => real (Ground.domain (t n))) ∈ W →
      omegaGraph (fun n => Ground.labels (F n)) ∈ W →
      ∃ p, MapCode W p ∧ ∀ i, L.term (p i) = t i) :
    Projected W N R L ν := by
  intro t F c paths values cl
  obtain ⟨f,mf,e⟩ := locate c paths values
  obtain ⟨C,eq,μ,b,m,_⟩ := law.sublisting (t := t) (fun i => ⟨f i,e i⟩) cl
  have u : ∀ i, t i = L.term (f i) := fun i => (e i).symm
  have v : ∀ i, C.term i = L.term (f i) := by intro i; rw [eq,u]
  refine ⟨C,eq,μ,b,?_,⟨f,mf,u⟩,m,?_⟩
  · rw [m f u]
    exact Reindex.sample_code w wc law.coded mf
  intro B hb X hx sx xi
  obtain ⟨π,p,q,r⟩ := law.paired B hb X hx sx xi
  rw [m f u]
  exact ⟨_,Reindex.coupling v p,Reindex.meets v p q,Reindex.triple_code w wc r mf⟩

theorem TestLaw.projected (law : TestLaw W N K R L ν)
    (h : TransitiveZF N) (w : TransitiveZF W) (wc : InternalChoice W)
    {a : Position.Library N W} (l : Position.Lists (a.point h) L) :
    Projected W N R L ν := by
  exact law.projected_of_locator w wc (fun c paths values => a.addresses w h l c paths values)

variable {M D : Set V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {v : Mixed.Family}

/-- A single full law with simultaneous projection guarantees for all
outer lists, obtained before any sublisting, mask or reservoir is chosen. -/
theorem literal_projections (hm : M.Countable) (hc : InternalChoice M)
    (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (r : BranchReflection N v R)
    (free : Mixed.FreeOn (reals N) v)
    (d : System N ((site h e.height).ext G) v R) :
    let W := (site h e.height).ext G
    ∃ (L : Listing) (ν : ProbabilityMeasure Sample),
      range L.term = LiteralTerms N ∧ Position.CodedTests W N L ∧
      InternalTestLaw W N K R L ν ∧ Projected W N R L ν := by
  intro W
  obtain ⟨a,L,l,t,q,b,_⟩ := literal_listing hm hc hl hg m r free d
  have w : TransitiveZF W := (site h e.height).generic_extension h hg
  have wc := (site h e.height).full_choice h hg.1 w hc
  exact ⟨L,_,q,t,b,b.toTestLaw.projected m.zf w wc l⟩

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
