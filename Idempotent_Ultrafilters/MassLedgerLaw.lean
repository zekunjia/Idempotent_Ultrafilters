module

public import Idempotent_Ultrafilters.MassLedgerRegion
public import Idempotent_Ultrafilters.MassLedgerAddress
public import Idempotent_Ultrafilters.MassLedgerCoupling
public import Idempotent_Ultrafilters.LawProgramMain

/-! # A single marginal for a prescribed stationary recurrent law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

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

/-- The generic filter is decoded from the unshifted term answers alone.
Neither a choice of auxiliary joint extension nor auxiliary rows enter the marginal. -/
theorem internal {s : ℕ → Member (carrier m.zf)} {C : Listing}
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (onto : Function.Surjective s) (eq : ∀ i, C.term i = (indexing m.zf).term (s i)) :
    System.InternalTestLaw ((site h e.height).ext G) N K R C (marginal m.zf μ s) ∧
    ∃ u ∈ reals ((site h e.height).ext G), ∃ f, MapCode ((site h e.height).ext G) f ∧
      (marginal m.zf μ s).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, ∀ i k, C.tests i z k = Rel.Profile.Tag.reading f i z k := by
  let W := (site h e.height).ext G
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have sub := m.sub hg
  have hn := m.countable hm
  obtain ⟨c⟩ := Chart.exists_chart m.zf hc' hn ground coh
  have sc := (c.model.size e h hc hg m (hered m.zf hc')).2
  have cover := mass_cover e h hc hg m hc' c.model.stage.site.inside sc
  have sp := small_power_of_cover e h hc hg m c.model.stage.site.inside cover
  obtain ⟨u,mu,big,ok⟩ := c.region hn hw dc sub sc sp ret free.univ ms onto eq
  obtain ⟨fair,coded,paired⟩ := (indexing m.zf).coupled hm hc hg m hc' r free
    (mem m.zf) ground stat ret coh C s eq ms
  have good : ∀ z ∈ Sample.region u, (∃ Y, Law.Realizes C.tests z Y) ∧
      (Rel.Profile.Tag.raw z ∈ reals W → System.BoundedSample W N K C.tests z) := by
    intro z hz
    obtain ⟨H,gen,labels,seed,cov,inside,ultra,bit,_⟩ := ok z hz
    exact ⟨c.realizes gen cov ultra bit,fun mz =>
      c.bounded hc hl hg m gen (labels mz) seed cov inside ultra bit⟩
  have law : System.TestLaw W N K R C (marginal m.zf μ s) :=
    ⟨fair,coded,paired,_,(Sample.region_gdelta u).measurableSet,big,good⟩
  obtain ⟨f,mf,copy⟩ := c.address hw sub ms onto hn C
  have same : ∀ z ∈ Sample.region u, ∀ i k,
      C.tests i z k = Rel.Profile.Tag.reading f i z k := by
    intro z hz
    obtain ⟨H,_,_,_,_,_,_,_,ans,rows⟩ := ok z hz
    exact copy H z ans rows (good z hz).1
  exact ⟨⟨law,System.reflect_pairs hw dc mu mf big same (law.coupled hw),
    u,mu,Sample.region_gdelta _,big,good⟩,u,mu,f,mf,big,same⟩

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
