module

public import Idempotent_Ultrafilters.RelProfileObstruction
public import Idempotent_Ultrafilters.RelProfileSearch
public import Idempotent_Ultrafilters.RelTrackReflect

/-!
# A simultaneous hit from a branch of finite searches

The numerical track need not be increasing. Its range is unbounded,
and on each fixed row only values from a finite initial part of the
track can be exceptional.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set
open scoped symmDiff
open Bases (cell)

variable {M : Set V} {K : Bool → V} {A X : Set ℕ}

theorem hit_of_search (h : TransitiveZF M) (cl : ∀ b, Closed M K b)
    {b c : Bool} {w : ℕ → ℕ} (mw : MapCode M w)
    (e : ∀ n, ∃ u : ℕ → ℕ, MapCode M u ∧ (∀ i < n, u i = w i) ∧ Search K b c A X n u) :
    Hit M K A X := by
  have t := track_mem h mw
  have step (i : ℕ) : (i ∈ bits w 0 ∆ bits w 1 ↔ i ∈ A) ∧
      i ≤ cutoff w i ∧ cutoff w i ∈ X := by
    obtain ⟨u,_,p,_,_,hu⟩ := e (i + cell 0 i + cell 1 i + cell 4 i + 1)
    have a := p (cell 0 i) (by omega)
    have d := p (cell 1 i) (by omega)
    have k : cutoff u i = cutoff w i := p (cell 4 i) (by omega)
    obtain ⟨eq,le,mem,_⟩ := hu i (by omega)
    rw [k] at le mem
    exact ⟨by simpa only [mem_symmDiff,bits,mem_ofPred_eq,a,d] using eq,le,mem⟩
  refine ⟨b,c,_,t 0,_,t 1,_,t 2,_,t 3,?_,?_,Set.ext fun i => (step i).1,
    _,ranged h (cutoff_mem h mw),range_subset_iff.mpr (fun i => (step i).2.2),?_,?_⟩
  · apply approx_track h mw (cl b) 0 2
    intro n
    obtain ⟨u,mu,p,hu⟩ := e n
    exact ⟨u,mu,p,hu.1⟩
  · apply approx_track h mw (cl c) 1 3
    intro n
    obtain ⟨u,mu,p,hu⟩ := e n
    exact ⟨u,mu,p,hu.2.1⟩
  · exact infinite_of_forall_exists_gt fun i =>
      ⟨_,mem_range_self (i+1),lt_of_lt_of_le (Nat.lt_succ_self i) (step (i+1)).2.1⟩
  · intro j
    obtain ⟨l,hl⟩ := ((finite_Iio j).image (cutoff w)).bddAbove
    refine ⟨l+1,?_⟩
    rintro _ ⟨i,rfl⟩ hi
    have ji : j ≤ i := le_of_not_gt fun hji =>
      (Nat.not_succ_le_self l) (hi.trans (hl ⟨i,hji,rfl⟩))
    let m := cell j (cutoff w i)
    obtain ⟨u,_,p,_,_,hu⟩ := e (i + cell 4 i + cell 2 m + cell 3 m + 1)
    have k : cutoff u i = cutoff w i := p (cell 4 i) (by omega)
    have a := p (cell 2 m) (by omega)
    have d := p (cell 3 m) (by omega)
    have row := (hu i (by omega)).2.2.2 j ji
    rw [k] at row
    change m ∈ bits u 2 ∧ m ∈ bits u 3 at row
    change m ∈ bits w 2 ∧ m ∈ bits w 3
    simpa only [bits,mem_ofPred_eq,a,d] using row

end Idempotent_Ultrafilters.Universe.Rel.Profile
