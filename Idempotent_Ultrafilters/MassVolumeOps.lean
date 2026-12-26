module

public import Idempotent_Ultrafilters.MassVolume

/-! # Volume identities for simultaneous approximations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Stream

open ForcingName Filter

variable {M : Set V} {X C s t u v : V} {w : V → ℝ}

theorem inclusion_exclusion (a : Stream C w s) (b : Stream C w t) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w) (c : Stream C w u) (d : Stream C w v)
    (inter : ∀ i, readAt u i = readAt s i ∩ readAt t i)
    (join : ∀ i, readAt v i = readAt s i ∪ readAt t i) :
    volume w v + volume w u = volume w s + volume w t := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((d.tendsto h alg hw).add (c.tendsto h alg hw))
    ((a.tendsto h alg hw).add (b.tendsto h alg hw))
  apply Eventually.of_forall
  intro i
  simp only [join,inter]
  exact hw.inclusion_exclusion h (a.at_mem h alg i) (b.at_mem h alg i)

theorem partition (a : Stream C w s) (b : Stream C w t) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w) (c : Stream C w u) (d : Stream C w v)
    (inter : ∀ i, readAt u i = readAt s i ∩ readAt t i)
    (diff : ∀ i, readAt v i = readAt s i \ readAt t i) :
    volume w s = volume w u + volume w v := by
  apply tendsto_nhds_unique_of_eventuallyEq (a.tendsto h alg hw)
    ((c.tendsto h alg hw).add (d.tendsto h alg hw))
  apply Eventually.of_forall
  intro i
  simp only [inter,diff]
  exact hw.split h (a.at_mem h alg i) (b.at_mem h alg i)

theorem volume_zero_eventually (a : Stream C w s) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (empty : ∀ᶠ i in atTop, readAt s i = ∅) : volume w s = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (a.tendsto h alg hw) tendsto_const_nhds
  exact empty.mono fun i e => (congrArg w e).trans (hw.empty h)

theorem volume_zero (a : Stream C w s) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (empty : ∀ i, readAt s i = ∅) : volume w s = 0 :=
  a.volume_zero_eventually h alg hw (Eventually.of_forall empty)

/-- Eventual pointwise disjointness suffices; no uniformity in a second
index is required. -/
theorem null_of_disjoint (c : Stream C w u) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (inter : ∀ i, readAt u i = readAt s i ∩ readAt t i)
    (dis : ∀ᶠ i in atTop, ∀ x ∈ readAt s i, x ∉ readAt t i) : volume w u = 0 := by
  apply c.volume_zero_eventually h alg hw
  filter_upwards [dis] with i e
  rw [inter]
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_inter,ZFSet.notMem_empty,iff_false]
  exact fun m => e x m.1 m.2

end Idempotent_Ultrafilters.Universe.Mass.Stream
