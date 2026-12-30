module

public import Idempotent_Ultrafilters.MassLedgerInput
public import Idempotent_Ultrafilters.MassLedgerWin
public import Idempotent_Ultrafilters.MassLedgerMeaning
public import Idempotent_Ultrafilters.MassLedgerAction

/-! # Transfer from ground cylinder prices, with no prescribed auxiliary rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

variable {μ : ProbabilityMeasure (Signals N B)}

theorem Ground.comparisons (a : Ground N B μ) (h : TransitiveZF N) (hc : InternalChoice N)
    (hm : N.Countable) (mb : B ∈ N) (q : Syntax N B) :
    ∃ Paid, Comparisons (μ.map q.board) Paid := by
  obtain ⟨w,hw,z,e⟩ := a.present h hc hm mb
  let d : Model N := ⟨h,hc,B,mb,w,hw⟩
  rw [← e,Law.Cube.map_map _ q.board_measurable z.raw_measurable]
  exact Ledger.comparisons z (d.equation q) (d.equation_term q) _
    (q.board_measurable.comp z.raw_measurable) (z.agreement q)

variable {M D₀ : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D₀ K} {h : TransitiveZF M}

theorem Ground.transfer (a : Ground N B μ) (hm : M.Countable) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (hc' : InternalChoice N) (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
    (mb : B ∈ N) (q : Syntax N B) (stat : Stationary m.zf μ) (ret : q.Recurs μ v) :
    Simultaneous ((site h e.height).ext G) R (μ.map (q.observe (origin m.zf))) := by
  obtain ⟨P,p⟩ := a.comparisons m.zf hc' (m.countable hm) mb q
  have b := Ledger.simultaneous e h hc hg r m (m.sub hg) free mb
    (q.same m.zf μ stat) (q.shifts m.zf μ) (q.recurrent μ ret) p
  rw [Law.Cube.map_map _ (side_measurable _) q.board_measurable] at b
  exact b

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
