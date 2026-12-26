module

public import Idempotent_Ultrafilters.MassHull
public import Idempotent_Ultrafilters.MassGap

/-! # Uniform approximation of an internal family from below -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

open Filter
open scoped Topology

def Near (d : Space M) (U : V) (n : ℕ) (a : V) :=
  a ∈ d.C ∧
    (∀ s ∈ U, gap d.w s (constant a) < frac 1 n) ∧
      ∃ s ∈ U, gap d.w (constant a) s < frac 1 n

theorem UpperHull.near (e : d.UpperHull A U) (n : ℕ) :
    ∃ a ∈ M, d.Near U n a := by
  let F := volume d.w '' {s | s ∈ U}
  have bound : BddAbove F := by
    refine ⟨1,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (((e s).mp hs).1.2.bounds d.model d.alg d.charge).2
  have ne : F.Nonempty := by
    obtain ⟨s,hs⟩ := e.nonempty
    exact ⟨_,s,hs,rfl⟩
  have p : 0 < frac 1 n / 2 := by unfold frac; positivity
  obtain ⟨_,⟨s,hs,rfl⟩,near⟩ :=
    exists_lt_of_lt_csSup ne (sub_lt_self (sSup F) p)
  have a := ((e s).mp hs).1.2
  obtain ⟨i,lo,hi⟩ := (((a.diff_constant d.model d.alg d.charge).eventually (gt_mem_nhds p)).and
    ((a.constant_diff d.model d.alg d.charge).eventually (gt_mem_nhds p))).exists
  refine ⟨_,a.at_mem d.model d.alg i,a.2.1 i,?_,s,hs,lt_trans hi ?_⟩
  · intro t ht
    have b := ((e t).mp ht).1.2
    have c := constant_stream d.model d.alg d.charge (a.2.1 i)
    have le := gap_triangle d.model d.alg d.charge b a c
    rw [gap_join d.model d.alg d.charge b a] at le
    have sup := le_csSup bound (show volume d.w (Mass.join t s) ∈ F from ⟨_,e.join ht hs,rfl⟩)
    change gap d.w s (constant (readAt s i)) < frac 1 n / 2 at lo
    linarith
  · linarith

end Idempotent_Ultrafilters.Universe.Mass.Space
