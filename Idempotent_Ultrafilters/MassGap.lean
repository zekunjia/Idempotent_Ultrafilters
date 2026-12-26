module

public import Idempotent_Ultrafilters.MassSite
public import Idempotent_Ultrafilters.MassVolumeOps

/-! # One-sided gap between event streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology

noncomputable def gap (w : V → ℝ) (s t : V) : ℝ := volume w (diff s t)

variable {M : Set V} {X C s t u : V} {w : V → ℝ}
  (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)

include h alg hw

theorem gap_nonneg (a : Stream C w s) (b : Stream C w t) : 0 ≤ gap w s t :=
  ((a.diff b h alg hw).bounds h alg hw).1

theorem gap_zero_iff (a : Stream C w s) (b : Stream C w t) :
    gap w s t = 0 ↔ Below w s t := by
  rw [below_iff h alg hw a b,(a.diff b h alg hw).mass_eq,not_lt]
  exact ⟨fun e => e.le,fun e => le_antisymm e (gap_nonneg h alg hw a b)⟩

theorem gap_tendsto (a : Stream C w s) (b : Stream C w t) :
    Tendsto (fun i => w (readAt s i \ readAt t i)) atTop (𝓝 (gap w s t)) := by
  simpa only [gap,readAt_diff] using (a.diff b h alg hw).tendsto h alg hw

theorem gap_triangle (a : Stream C w s) (b : Stream C w t) (c : Stream C w u) :
    gap w s u ≤ gap w s t + gap w t u :=
  le_of_tendsto_of_tendsto' (gap_tendsto h alg hw a c)
    ((gap_tendsto h alg hw a b).add (gap_tendsto h alg hw b c))
    (fun i => hw.diff_triangle h (a.at_mem h alg i) (b.at_mem h alg i) (c.at_mem h alg i))

theorem gap_join (a : Stream C w s) (b : Stream C w t) :
    gap w s t = volume w (join s t) - volume w t := by
  have d := a.meet b h alg hw
  have x := a.inclusion_exclusion b h alg hw d (a.join b h alg hw)
    (readAt_meet s t) (readAt_join s t)
  have y := a.partition b h alg hw d (a.diff b h alg hw)
    (readAt_meet s t) (readAt_diff s t)
  unfold gap
  linarith

end Idempotent_Ultrafilters.Universe.Mass
