module

public import Idempotent_Ultrafilters.MassStream
public import Idempotent_Ultrafilters.MassChargeOps

/-! # Convergence of charges of approximating events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter
open scoped Topology symmDiff

variable {X C s t : V} {w : V → ℝ}

noncomputable def volume (w : V → ℝ) (s : V) : ℝ :=
  limUnder atTop (fun i => w (readAt s i))

theorem Stream.at_mem (a : Stream C w s) (h : TransitiveZF M)
    (alg : Algebra M X C) (i : ℕ) : readAt s i ∈ M :=
  h.transitive alg.family (a.2.1 i)

theorem Stream.tendsto (a : Stream C w s) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w) :
    Tendsto (fun i => w (readAt s i)) atTop (𝓝 (volume w s)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨n,hn⟩ := a.2.2 k
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  refine (hw.abs_sub_le h (a.at_mem h alg i) (a.at_mem h alg j)).trans_lt
    ((hn i hi j hj).trans ?_)
  simpa only [frac,Nat.cast_one] using hk

theorem Stream.bounds (a : Stream C w s) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w) : volume w s ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (a.tendsto h alg hw)
    (Eventually.of_forall fun i => hw.bounded _ (a.at_mem h alg i))

end Idempotent_Ultrafilters.Universe.Mass
