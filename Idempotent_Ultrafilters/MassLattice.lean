module

public import Idempotent_Ultrafilters.MassOrder
public import Idempotent_Ultrafilters.MassStreamOps

/-! # Lattice laws for inclusion modulo vanishing error -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Below

open ForcingName Filter
open scoped Topology

variable {M : Set V} {X C s t u : V} {w : V → ℝ}

theorem meet_left (h : TransitiveZF M) (hw : Charge M X w) (s t : V) :
    Below w (Mass.meet s t) s :=
  of_subset h hw fun i => by rw [readAt_meet]; exact fun _ e => (ZFSet.mem_inter.mp e).1

theorem meet_right (h : TransitiveZF M) (hw : Charge M X w) (s t : V) :
    Below w (Mass.meet s t) t :=
  of_subset h hw fun i => by rw [readAt_meet]; exact fun _ e => (ZFSet.mem_inter.mp e).2

theorem join_left (h : TransitiveZF M) (hw : Charge M X w) (s t : V) :
    Below w s (Mass.join s t) :=
  of_subset h hw fun i => by rw [readAt_join]; exact fun _ e => ZFSet.mem_union.mpr (Or.inl e)

theorem join_right (h : TransitiveZF M) (hw : Charge M X w) (s t : V) :
    Below w t (Mass.join s t) :=
  of_subset h hw fun i => by rw [readAt_join]; exact fun _ e => ZFSet.mem_union.mpr (Or.inr e)

theorem diff_left (h : TransitiveZF M) (hw : Charge M X w) (s t : V) :
    Below w (Mass.diff s t) s :=
  of_subset h hw fun i => by rw [readAt_diff]; exact fun _ e => (ZFSet.mem_sdiff.mp e).1

private theorem union_null (h : TransitiveZF M) (hw : Charge M X w) {A B : ℕ → V}
    (ma : ∀ i, A i ∈ M) (mb : ∀ i, B i ∈ M)
    (ta : Tendsto (fun i => w (A i)) atTop (𝓝 0))
    (tb : Tendsto (fun i => w (B i)) atTop (𝓝 0)) :
    Tendsto (fun i => w (A i ∪ B i)) atTop (𝓝 0) :=
  squeeze_zero (fun i => (hw.bounded _ (Reflection.union_mem h (ma i) (mb i))).1)
    (fun i => hw.union_le h (ma i) (mb i))
    (by simpa only [add_zero] using ta.add tb)

theorem meet (ab : Below w s t) (ac : Below w s u) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (a : Stream C w s) (b : Stream C w t) (c : Stream C w u) :
    Below w s (Mass.meet t u) := by
  have eq (i) : readAt s i \ readAt (Mass.meet t u) i =
      (readAt s i \ readAt t i) ∪ (readAt s i \ readAt u i) := by
    ext z
    simp only [readAt_meet,ZFSet.mem_inter,ZFSet.mem_sdiff,ZFSet.mem_union]
    tauto
  simp only [Below,eq]
  exact union_null h hw (fun i => internal_diff h (a.at_mem h alg i) (b.at_mem h alg i))
    (fun i => internal_diff h (a.at_mem h alg i) (c.at_mem h alg i)) ab ac

theorem join (ac : Below w s u) (bc : Below w t u) (h : TransitiveZF M)
    (alg : Algebra M X C) (hw : Charge M X w)
    (a : Stream C w s) (b : Stream C w t) (c : Stream C w u) :
    Below w (Mass.join s t) u := by
  have eq (i) : readAt (Mass.join s t) i \ readAt u i =
      (readAt s i \ readAt u i) ∪ (readAt t i \ readAt u i) := by
    ext z
    simp only [readAt_join,ZFSet.mem_sdiff,ZFSet.mem_union]
    tauto
  simp only [Below,eq]
  exact union_null h hw (fun i => internal_diff h (a.at_mem h alg i) (c.at_mem h alg i))
    (fun i => internal_diff h (b.at_mem h alg i) (c.at_mem h alg i)) ac bc

end Idempotent_Ultrafilters.Universe.Mass.Below
