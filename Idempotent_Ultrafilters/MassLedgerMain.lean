module

public import Idempotent_Ultrafilters.MassLedgerLaw
public import Idempotent_Ultrafilters.MassLedgerCatalogue
public import Idempotent_Ultrafilters.LawSublistingMain

/-! # All ground terms, with explicit full and sublisting marginals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

theorem projected (h : TransitiveZF N) (w : TransitiveZF W) (wc : InternalChoice W)
    {s : ℕ → Member (carrier h)} {L : Listing} {K : V} {ρ : ProbabilityMeasure Law.Sample}
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (eq : ∀ i, L.term i = (indexing h).term (s i)) (law : System.TestLaw W N K R L ρ) :
    System.Projected W N R L ρ := by
  apply law.projected_of_locator w wc
  intro t F c paths values
  obtain ⟨u,mu,q⟩ := addresses h w c paths values
  let P (i j : ℕ) := (s j).val = (u i).val
  have ex : ∀ i, ∃ j, P i j := by
    intro i
    obtain ⟨j,p⟩ := onto (u i)
    exact ⟨j,congrArg Subtype.val p⟩
  have test : Diagonal.BinaryTest W P := fun hi hj =>
    (Diagonal.term w ms hj).eq (Diagonal.term w mu hi)
  have p : Unary W (Diagonal.pick ex) := Diagonal.least w test ex
  refine ⟨_,p.graph_mem w,fun i => ?_⟩
  rw [eq,show s (Diagonal.pick ex i) = u i from Subtype.ext (Diagonal.pick_spec ex i),q]

open Indexing

variable {M D₀ : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D₀ K} {h : TransitiveZF M}
  (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
  (hg : (site h e.height).GroundGeneric G)
  (m : Intermediate e h G N) (hc' : InternalChoice N)
  (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
  {μ : ProbabilityMeasure (Signals N (carrier m.zf))}
  (ground : Ground N (carrier m.zf) μ) (stat : Stationary m.zf μ)
  (ret : (indexing m.zf).Returns μ v) (coh : (indexing m.zf).Coherent μ)

include hm hc hl hg m hc' r free ground stat ret coh

/-- Full test law and all its sublisting couplings. The prescribed
seed and answer law is fixed before enumerating the test language. -/
theorem full :
    let W := (site h e.height).ext G
    ∃ (s : ℕ → Member (carrier m.zf)) (C : Listing),
      let ρ := marginal m.zf μ s
      omegaGraph (fun i => (s i).val) ∈ W ∧ Function.Surjective s ∧
      (∀ i, C.term i = (indexing m.zf).term (s i)) ∧
      range C.term = System.LiteralTerms N ∧ Position.CodedTests W N C ∧
      System.InternalTestLaw W N K R C ρ ∧ System.Projected W N R C ρ ∧
      ∃ u ∈ reals W, ∃ f, MapCode W f ∧ ρ.toMeasure (Sample.region u) = 1 ∧
        ∀ z ∈ Sample.region u, ∀ i k, C.tests i z k = Rel.Profile.Tag.reading f i z k := by
  intro W
  have w := (site h e.height).generic_extension h hg
  have wc := (site h e.height).full_choice h hg.1 w hc
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m hc'
  obtain ⟨a⟩ := Position.library w p mp onto
  obtain ⟨C,eq,idx⟩ := catalogue a m.zf w
  have ms := slots_mem a m.zf w
  have all := slots_onto a m.zf
  obtain ⟨law,read⟩ := internal hm hc hl hg m hc' r free ground stat ret coh ms all eq
  refine ⟨_,C,ms,all,eq,?_,idx,law,projected m.zf w wc ms all eq law.toTestLaw,read⟩
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    rw [eq]
    exact (indexing m.zf).literal m.zf _
  intro lit
  obtain ⟨L,i,live',rfl⟩ := (Layout.Graft.Native.literal_iff m.zf t).mp lit
  obtain ⟨j,pj⟩ := all ⟨address L i,(live m.zf L i).mpr live'⟩
  refine ⟨j,?_⟩
  rw [eq,pj]
  exact value m.zf rfl

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
