module

public import Idempotent_Ultrafilters.RelativeLLevels
public import Idempotent_Ultrafilters.RelativeLOperations
public import Idempotent_Ultrafilters.ReflectFormula

/-!
# Transitivity, ordinal coverage and continuity of relative levels

A level may already contain ordinals beyond its index because the seed
need not be empty. If the index is missing, its predecessors exhaust
the ordinal part, which is definable over the whole level.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Hierarchy Reflection

variable {R a b Y : V}

theorem seed_subset_level (R a : V) : R ⊆ level R a :=
  fun _ hx => mem_level.mpr (Or.inl hx)

theorem step_subset_level (R : V) (hab : a ∈ b) : step (level R a) ⊆ level R b :=
  fun _ hx => mem_level.mpr (Or.inr ⟨a,hab,hx⟩)

theorem level_mem_level (R : V) (hab : a ∈ b) : level R a ∈ level R b :=
  step_subset_level R hab (self_mem_step _)

theorem level_transitive (tr : R.IsTransitive) (ha : a.IsOrdinal) :
    (level R a).IsTransitive := by
  intro x hx y hy
  rcases mem_level.mp hx with h | ⟨b,hb,h⟩
  · exact seed_subset_level R a (tr.mem_trans hy h)
  · exact level_mono R (ha.subset_of_mem hb) ((mem_step.mp h).sub hy)

/-- With a transitive seed the successor is precisely the definable-subset
operation, without any extra contribution from the earlier levels. -/
theorem level_succ (tr : R.IsTransitive) (ha : a.IsOrdinal) :
    level R (insert a a) = step (level R a) := by
  apply le_antisymm
  · intro x hx
    have up := subset_step (level_transitive tr ha)
    rcases mem_level.mp hx with h | ⟨b,hb,h⟩
    · exact up (seed_subset_level R a h)
    rcases ZFSet.mem_insert_iff.mp hb with rfl | he
    · exact h
    · exact up (step_subset_level R he h)
  · exact step_subset_level R (ZFSet.mem_insert_iff.mpr (Or.inl rfl))

/-- If a transitive set contains every predecessor of an ordinal, the
ordinal itself belongs to its definable-subset stage. -/
theorem ordinal_mem_step (tr : Y.IsTransitive) (ha : a.IsOrdinal) (hs : a ⊆ Y) :
    a ∈ step Y := by
  by_cases he : a ∈ Y
  · exact subset_step tr he
  have eq : ordinalPart Y = a := by
    ext x
    rw [mem_ordinalPart]
    constructor
    · rintro ⟨hx,ho⟩
      rcases ho.mem_or_subset ha with h | sub
      · exact h
      exfalso
      rcases ha.eq_or_mem_of_subset ho sub with rfl | h
      · exact he hx
      · exact he (tr.mem_trans h hx)
    · exact fun hx => ⟨hs hx,ha.mem hx⟩
  exact eq ▸ ordinalPart_mem_step tr

theorem ordinal_subset_level (tr : R.IsTransitive) (ha : a.IsOrdinal) :
    a ⊆ level R a := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro b hb
    have ob := ha.mem hb
    exact step_subset_level R hb
      (ordinal_mem_step (level_transitive tr ob) ob (ih b hb ob))

theorem ordinal_mem_level (tr : R.IsTransitive) (ha : a.IsOrdinal) :
    a ∈ level R (insert a a) := by
  rw [level_succ tr ha]
  exact ordinal_mem_step (level_transitive tr ha) ha (ordinal_subset_level tr ha)

theorem limit_ordinal {s : ℕ → V} (hs : ∀ i, (s i).IsOrdinal) :
    (limit s).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x hx y hy
    obtain ⟨i,hi⟩ := mem_limit.mp hx
    exact mem_limit.mpr ⟨i,(hs i).mem_trans hy hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_limit.mp hx
    exact (hs i).mem hi

/-- The union equation holds even without monotonicity of the indices. -/
theorem level_limit (R : V) (s : ℕ → V) :
    level R (limit s) = limit (fun i => level R (s i)) := by
  ext x
  rw [mem_limit]
  constructor
  · intro hx
    rcases mem_level.mp hx with h | ⟨a,ha,h⟩
    · exact ⟨0,seed_subset_level R _ h⟩
    obtain ⟨i,hi⟩ := mem_limit.mp ha
    exact ⟨i,step_subset_level R hi h⟩
  · rintro ⟨i,hi⟩
    exact level_mono R (fun _ h => mem_limit.mpr ⟨i,h⟩) hi

end Idempotent_Ultrafilters.Universe.RelativeL
