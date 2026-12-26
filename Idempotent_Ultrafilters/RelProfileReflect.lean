module

public import Idempotent_Ultrafilters.RelProfileHit

/-! # Reflection of coupled profiles from external closures -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open scoped symmDiff
open Bases (cell)

variable {K : Bool → V} {A B C R S X : Set ℕ} {b c : Bool}

private theorem initial_map (h : TransitiveZF M) (k : ℕ → ℕ) (n : ℕ) :
    ∃ g : ℕ → ℕ, MapCode M g ∧ ∀ i < n, g i = k i := by
  classical
  let E := (fun i => cell i (k i)) '' Iio n
  refine ⟨_,Recovery.map_code h (Two.finite_real h ((finite_Iio n).image
    (fun i => cell i (k i)))),?_⟩
  intro i hi
  change Nat.find (Recovery.total E i) = k i
  rcases Nat.find_spec (Recovery.total E i) with ⟨j,_,e⟩|e
  · obtain ⟨rfl,eq⟩ := Bases.cell_injective e
    exact eq.symm
  · exact (e _ ⟨i,hi,rfl⟩).elim

/-- The two masks and their test matrices may all lie outside M.
Only the translation and the reservoir need to be internal. -/
theorem reflect_pair (h : TransitiveZF M) (hc : InternalChoice M)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b)
    (ma : A ∈ reals M) (mx : X ∈ reals M)
    (a : Adherent M K b B R) (d : Adherent M K c C S) (eq : B ∆ C = A)
    (freq : ∀ i : ℕ, ∃ m ≥ i, m ∈ X ∧
      ∀ j ≤ i, cell j m ∈ R ∧ cell j m ∈ S) : Hit M K A X := by
  choose k hk hx hrows using freq
  suffices e : ∀ n, ∃ w : ℕ → ℕ, MapCode M w ∧
      (∀ i < n, w i = packed B C R S k i) ∧ Search K b c A X n w by
    obtain ⟨w,mw,s⟩ := reflect_track_exact h hc (Q := Search K b c A X)
      (search_def h wk ma mx b c) e
    exact hit_of_search h cl mw s
  intro n
  obtain ⟨g,mg,eg⟩ := initial_map h k n
  obtain ⟨l,hl⟩ := (((finite_Iio n).prod (finite_Iio n)).image
    (fun p => cell p.1 (k p.2))).bddAbove
  obtain ⟨B',mb,R',mr,eb,ab⟩ := a (n+l+1)
  obtain ⟨C',mc,S',ms,ec,ac⟩ := d (n+l+1)
  refine ⟨_,packed_mem h mb mc mr ms mg,packed_agree ?_,?_⟩
  · intro i hi
    have u := ab i (by omega)
    have v := ac i (by omega)
    exact ⟨u.1,v.1,u.2,v.2,eg i hi⟩
  · simp only [Search,bits_packed_zero,bits_packed_one,bits_packed_two,
      bits_packed_three,cutoff_packed]
    refine ⟨eb,ec,?_⟩
    intro i hi
    rw [eg i hi]
    refine ⟨?_,hk i,hx i,?_⟩
    · rw [← eq,mem_symmDiff,mem_symmDiff]
      simp only [(ab i (by omega)).1,(ac i (by omega)).1]
    · intro j hj
      have t : cell j (k i) ≤ l := hl ⟨(j,i),⟨hj.trans_lt hi,hi⟩,rfl⟩
      exact ⟨(ab _ (by omega)).2.mpr (hrows i j hj).1,
        (ac _ (by omega)).2.mpr (hrows i j hj).2⟩

end Profile

end Idempotent_Ultrafilters.Universe.Rel
