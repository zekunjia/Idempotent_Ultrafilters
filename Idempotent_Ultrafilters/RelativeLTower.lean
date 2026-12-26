module

public import Idempotent_Ultrafilters.RelativeLOrder
public import Idempotent_Ultrafilters.RelativeLTables
public import Idempotent_Ultrafilters.RelativeLBounds
public import Idempotent_Ultrafilters.ReflectRelative

/-! # Reflection bounds for the hierarchy over a seed -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

open Reflection

variable {R a : V} {n : ℕ}

noncomputable abbrev build (M : Set V) (R : V) := tower M (level R)

theorem build_sub (h : TransitiveZF M) (mr : R ∈ M) : build M R ⊆ M :=
  tower_sub h (level_map h mr)

theorem build_down (tr : R.IsTransitive) {x y : V} (mx : x ∈ build M R) (hy : y ∈ x) :
    y ∈ build M R := by
  obtain ⟨a,ma,oa,e⟩ := mx
  exact ⟨a,ma,oa,level_transitive tr oa _ e hy⟩

theorem step_subset (h : TransitiveZF M) (R : V) (ma : a ∈ M) (oa : a.IsOrdinal) :
    ∀ x ∈ step (level R a), x ∈ build M R :=
  fun _ hx => ⟨_,insert_mem h ma ma,ZFSet.isOrdinal_succ oa,
    step_subset_level R (ZFSet.mem_insert a a) hx⟩

theorem level_inside (h : TransitiveZF M) (R : V) (ma : a ∈ M) (oa : a.IsOrdinal) :
    level R a ∈ build M R :=
  step_subset h R ma oa _ (self_mem_step _)

theorem ready_level (h : TransitiveZF M) (mr : R ∈ M) (tr : R.IsTransitive)
    (φ : Formula n) (ma : a ∈ M) (oa : a.IsOrdinal) :
    ∃ b ∈ M, b.IsOrdinal ∧ level R a ⊆ level R b ∧
      Ready (build M R) (level R a) (level R b) φ := by
  have d : Endomap M (level R) := level_map h mr
  obtain ⟨Y,my,sy,ready⟩ := relative_ready_exists h (build_sub h mr)
    (fun tx => tower_def h d tx) (level_mem h mr ma) φ
  have u : ∀ x ∈ insert (level R a) Y, x ∈ build M R := by
    intro x hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl | he
    · exact level_inside h R ma oa
    exact sy x he
  obtain ⟨b,mb,ob,sb⟩ := bound h d (level_mono R) _ (insert_mem h (level_mem h mr ma) my) u
  exact ⟨b,mb,ob,level_transitive tr ob _ (sb (ZFSet.mem_insert _ _)),
    ready.mono (fun _ e => sb (ZFSet.mem_insert_of_mem _ e))⟩

end Idempotent_Ultrafilters.Universe.RelativeL
