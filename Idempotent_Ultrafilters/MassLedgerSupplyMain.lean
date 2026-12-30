module

public import Idempotent_Ultrafilters.MassLedgerMain
public import Idempotent_Ultrafilters.MassLedgerSupplyShift
public import Idempotent_Ultrafilters.MassLedgerSupplyGround
public import Idempotent_Ultrafilters.MassLedgerSupplyReturn

/-! # A witness for the hypotheses of the prescribed-law theorem -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

/-- A law obtained from the transfinite construction, on precisely the
coordinates used for the prescribed-law transfer. -/
theorem witness (d : System N W v R) (hm : N.Countable) (hu : univ ∈ v) :
    Ground N (carrier d.model) (supplied d) ∧ Stationary d.model (supplied d) ∧
    (indexing d.model).Returns (supplied d) v ∧ (indexing d.model).Coherent (supplied d) :=
  ⟨supplied_ground d hm hu,supplied_stationary d,supplied_returns d hm hu,
    supplied_coherent d hm⟩

theorem existence {M D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ C ∈ reals W, C.Infinite →
    ∃ N : Set V, ∃ v : Mixed.Family, ∃ R ∈ reals W, ∃ m : Intermediate e h G N,
      InternalChoice N ∧ N ⊆ W ∧ z ∈ reals N ∧ family v ∈ N ∧ SelectiveOn N v ∧
      C ∈ v ∧ R ⊆ C ∧ Pseudo v R ∧ BranchReflection N v R ∧
      ∃ μ : ProbabilityMeasure (Signals N (carrier m.zf)), Ground N (carrier m.zf) μ ∧
        Stationary m.zf μ ∧ (indexing m.zf).Returns μ v ∧ (indexing m.zf).Coherent μ := by
  intro W z mz C mc ci
  obtain ⟨N,v,R,mR,m,sub,mz',mv,sel,cv,rc,ps,r,⟨d⟩⟩ :=
    supply e h hm hc hg z mz C mc ci
  exact ⟨N,v,R,mR,m,d.choice,sub,mz',mv,sel,cv,rc,ps,r,supplied d,
    witness d (m.countable hm) sel.1.univ⟩

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
