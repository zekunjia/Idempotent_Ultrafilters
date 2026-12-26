module

public import Idempotent_Ultrafilters.RelProfileCode

/-! # Finite witnesses for the closed signed-profile relation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open scoped symmDiff
open Bases (cell)

variable {K : Bool → V} {X Y : Set ℕ} {z : ℕ → ℕ}

/-- Membership in the relative closure, also for external pairs. -/
def Adherent (M : Set V) (K : Bool → V) (b : Bool) (A R : Set ℕ) :=
  ∀ k : ℕ, ∃ B ∈ reals M, ∃ S ∈ reals M, RelWitness K b B S ∧
    ∀ i < k, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R)

theorem approx_track (h : TransitiveZF M) (hz : MapCode M z)
    {b : Bool} (cl : Closed M K b) (s t : ℕ)
    (ap : ∀ n, ∃ w : ℕ → ℕ, MapCode M w ∧ (∀ i < n, w i = z i) ∧
      RelWitness K b (bits w s) (bits w t)) :
    RelWitness K b (bits z s) (bits z t) := by
  apply cl _ (track_mem h hz s) _ (track_mem h hz t)
  intro k
  obtain ⟨n,hn⟩ := (((finite_Iio k).image (cell s)).union
    ((finite_Iio k).image (cell t))).bddAbove
  obtain ⟨w,mw,d,hw⟩ := ap (n+1)
  refine ⟨_,track_mem h mw s,_,track_mem h mw t,hw,?_⟩
  intro i hi
  have a := d (cell s i) (Nat.lt_succ_of_le (hn (.inl ⟨i,hi,rfl⟩)))
  have c := d (cell t i) (Nat.lt_succ_of_le (hn (.inr ⟨i,hi,rfl⟩)))
  simp only [bits, mem_ofPred_eq, a, c, and_self]

theorem join_closed (h : TransitiveZF M) (cl : ∀ b, Closed M K b) :
    Analytic.PrefixClosed M (Join K) := by
  intro X _ Y _ z hz ap
  refine ⟨approx_track h hz (cl false) 0 2 ?_,approx_track h hz (cl true) 1 3 ?_,?_,?_⟩
  · intro n
    obtain ⟨_,_,_,_,w,mw,hw,d⟩ := ap n
    exact ⟨w,mw,fun i hi => (d i hi).2.2,hw.1⟩
  · intro n
    obtain ⟨_,_,_,_,w,mw,hw,d⟩ := ap n
    exact ⟨w,mw,fun i hi => (d i hi).2.2,hw.2.1⟩
  · ext i
    obtain ⟨U,_,V,_,w,_,hw,d⟩ := ap (i + cell 0 i + cell 1 i + 1)
    have a := (d (cell 0 i) (by omega)).2.2
    have b := (d (cell 1 i) (by omega)).2.2
    rw [← (d i (by omega)).1, ← hw.2.2.1]
    simp only [mem_symmDiff, bits, mem_ofPred_eq, a, b]
  · intro i m hm he
    let j := cell i m
    obtain ⟨U,_,V,_,w,_,hw,d⟩ := ap (m + cell 4 i + cell 2 j + cell 3 j + 1)
    have a := (d (cell 2 j) (by omega)).2.2
    have b := (d (cell 3 j) (by omega)).2.2
    have c : cutoff w i = cutoff z i := (d (cell 4 i) (by omega)).2.2
    have e := hw.2.2.2 i m ((d m (by omega)).2.1.mpr hm) (c.symm ▸ he)
    change j ∈ bits w 2 ∧ j ∈ bits w 3 at e
    simpa only [bits, mem_ofPred_eq, a, b] using e

end Profile

end Idempotent_Ultrafilters.Universe.Rel
