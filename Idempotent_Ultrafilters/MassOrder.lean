module

public import Idempotent_Ultrafilters.MassVolume

/-! # Inclusion modulo vanishing one-sided error -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology

variable {M : Set V} {X C s t u : V} {w : V → ℝ}

def Below (w : V → ℝ) (s t : V) : Prop :=
  Tendsto (fun i => w (readAt s i \ readAt t i)) atTop (𝓝 0)

theorem Charge.diff_triangle (hw : Charge M X w) (h : TransitiveZF M)
    {A B D : V} (ha : A ∈ M) (hb : B ∈ M) (hd : D ∈ M) :
    w (A \ D) ≤ w (A \ B) + w (B \ D) := by
  have ab := internal_diff h ha hb
  have bd := internal_diff h hb hd
  refine le_trans (hw.mono h (internal_diff h ha hd) (Reflection.union_mem h ab bd) ?_)
    (hw.union_le h ab bd)
  intro z hz
  rw [ZFSet.mem_sdiff] at hz
  rw [ZFSet.mem_union,ZFSet.mem_sdiff,ZFSet.mem_sdiff]
  tauto

namespace Below

theorem of_eventually (h : TransitiveZF M) (hw : Charge M X w)
    (e : ∀ᶠ i in atTop, readAt s i ⊆ readAt t i) : Below w s t := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [e] with i sub
  have eq : readAt s i \ readAt t i = ∅ := by
    ext z
    exact iff_of_false (fun he => (ZFSet.mem_sdiff.mp he).2 (sub (ZFSet.mem_sdiff.mp he).1))
      (ZFSet.notMem_empty z)
  exact (congrArg w eq).trans (hw.empty h)

theorem of_subset (h : TransitiveZF M) (hw : Charge M X w)
    (sub : ∀ i, readAt s i ⊆ readAt t i) : Below w s t :=
  of_eventually h hw (Eventually.of_forall sub)

theorem refl (h : TransitiveZF M) (hw : Charge M X w) (s : V) : Below w s s :=
  of_subset h hw (fun _ _ e => e)

theorem trans (ab : Below w s t) (bc : Below w t u) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (a : Stream C w s) (b : Stream C w t) (c : Stream C w u) : Below w s u := by
  unfold Below at *
  exact squeeze_zero
    (fun i => (hw.bounded _ (internal_diff h (a.at_mem h alg i) (c.at_mem h alg i))).1)
    (fun i => hw.diff_triangle h (a.at_mem h alg i) (b.at_mem h alg i) (c.at_mem h alg i))
    (by simpa only [add_zero] using ab.add bc)

theorem mono (ab : Below w s t) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (a : Stream C w s) (b : Stream C w t) : volume w s ≤ volume w t := by
  unfold Below at ab
  have le (i : ℕ) : w (readAt s i) ≤ w (readAt t i) + w (readAt s i \ readAt t i) := by
    have ha := a.at_mem h alg i
    have hb := b.at_mem h alg i
    rw [hw.split h ha hb]
    exact add_le_add_left (hw.mono h (internal_inter h ha hb) hb
      (fun _ hz => (ZFSet.mem_inter.mp hz).2)) _
  simpa only [add_zero] using le_of_tendsto_of_tendsto' (a.tendsto h alg hw)
    ((b.tendsto h alg hw).add ab) le

end Below

end Idempotent_Ultrafilters.Universe.Mass
