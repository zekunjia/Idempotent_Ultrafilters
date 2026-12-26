module

public import Idempotent_Ultrafilters.RelFamily
public import Idempotent_Ultrafilters.RelUniversal
public import Idempotent_Ultrafilters.RelPatch
public import Idempotent_Ultrafilters.PureSite

/-! # Continuous simulation of a negated finitary test along a free limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

def Flip (M : Set V) (u : Mixed.Family) (i : ℕ) : Mixed.Family :=
  {x ∈ reals M | stage i x ∉ u}

theorem flip_rows (h : TransitiveZF M) (hu : family u ∈ M) (ht : Finitary M u) :
    ContinuousRows M (Flip M u) := by
  constructor
  · apply asSeq h
    apply familyAbstraction h (fun v x => stage (num (v 0)) x ∉ u)
    have s := stage_term h ((first M 0).num h).lift ((first M 1).toReal h)
    exact ((s.mem (Term.param hu)).congr fun _ _ => mem_family).neg
  · intro i
    obtain ⟨k,hk⟩ := ht
    obtain ⟨l,hl⟩ := stage_prefix i k
    exact ⟨l,fun x hx y hy e => and_congr (iff_of_true hx hy)
      (not_congr (hk _ (stage_mem h i hx) _ (stage_mem h i hy) (hl x y e)))⟩

/-- The complement of a universal preimage is implemented by one
continuous array, using only that the limit contains all tails. -/
def Simulates (M : Set V) (u r : Mixed.Family) (g : ℕ → Mixed.Family) : Prop :=
  ∀ x ∈ reals M, (universal x ∉ u ↔ {j | x ∈ g j} ∈ r)

theorem flip_simulates (h : TransitiveZF M) (hu : family u ∈ M) (ht : Finitary M u)
    (hr : Mixed.FreeOn (reals M) r) : Simulates M u r (Flip M u) := by
  have hf := (flip_rows h hu ht).1
  obtain ⟨k,hk⟩ := ht
  intro x hx
  obtain ⟨l,hl⟩ := stage_eventually x k
  have e (i : ℕ) (hi : i ∈ Ioi l) : x ∈ Flip M u i ↔ universal x ∉ u :=
    (and_iff_right hx).trans
      (not_congr (hk _ (stage_mem h i hx) _ (universal_mem h hx) (hl i (le_of_lt hi))))
  constructor
  · exact fun a => hr.upward (Pure.tail h hr l) (hf.test_mem h hx)
      (fun i hi => (e i hi).mpr a)
  · intro b
    obtain ⟨i,hi,hb⟩ := free_disjoint hr (Pure.tail h hr l) b
    exact (e i hi).mp hb

end Idempotent_Ultrafilters.Universe.Rel
