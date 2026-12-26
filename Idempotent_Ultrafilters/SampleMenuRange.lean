module

public import Idempotent_Ultrafilters.SampleMenu

/-! # Internal thinning of simultaneous menu readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Menu

open ForcingName Set

/-- There are arbitrarily late simultaneous readings of every finite row prefix. -/
def Frequent (d : Menu) (s t : ℕ → ℕ) (X : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ m ≥ k, m ∈ X ∧ ∀ j < k, d.agree s j m ∧ d.agree t j m

variable {W : Set V} {d : Menu} {s t : ℕ → ℕ} {X : Set ℕ}

/-- Select the first reading for each prefix. Its range is internal, and any
fixed row can fail only at one of the finitely many earlier selections. -/
theorem Frequent.thin (e : d.Frequent s t X) (h : TransitiveZF W) (hi : d.Indexed W)
    (hx : X ∈ reals W) (hs : MapCode W s) (ht : MapCode W t) :
    ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ d.Tail s Y ∧ d.Tail t Y := by
  let P (k m : ℕ) := k ≤ m ∧ m ∈ X ∧ ∀ j < k, d.agree s j m ∧ d.agree t j m
  have dP : Diagonal.BinaryTest W P := by
    intro l k m hk hm
    have x : RealTerm W (fun _ : Env l => X) := Term.param hx
    apply (Diagonal.le hk hm).and
    apply (FilterTest.digit hm x).and
    apply allNat h
    have j := (first W l).num h
    have i := numbered h j hm.lift
    have r : RealTerm W (fun _ : Env (l+1) => {n | d.row n}) := Term.param hi.row
    apply ((j.mem hk.lift).congr fun _ _ => nat_mem).imp
    exact (FilterTest.digit (numbered h i (apply_number h hs i)) r).and
      (FilterTest.digit (numbered h i (apply_number h ht i)) r)
  have total : ∀ k, ∃ m, P k m := e
  let f := Diagonal.pick total
  have p (k) : P k (f k) := Diagonal.pick_spec total k
  have mem : range f ∈ reals W :=
    Diagonal.range_mem h (Diagonal.least h dP total ((first W 1).num h))
  have large : (range f).Infinite :=
    infinite_of_forall_exists_gt fun n => ⟨f (n+1),mem_range_self _,(p (n+1)).1⟩
  have both (j : ℕ) : ∃ n : ℕ, ∀ m ≥ n, m ∈ range f → d.agree s j m ∧ d.agree t j m := by
    obtain ⟨n,hn⟩ := ((finite_Iic j).image f).bddAbove
    refine ⟨n+1,?_⟩
    rintro _ hm ⟨k,rfl⟩
    have jk : j < k := lt_of_not_ge fun hkj =>
      (Nat.not_succ_le_self n) (hm.trans (hn ⟨k,hkj,rfl⟩))
    exact (p k).2.2 j jk
  choose n hn using both
  exact ⟨_,mem,range_subset_iff.mpr (fun k => (p k).2.1),large,
    fun j => ⟨n j,fun m hm hy => (hn j m hm hy).1⟩,
    fun j => ⟨n j,fun m hm hy => (hn j m hm hy).2⟩⟩

end Idempotent_Ultrafilters.Universe.Sample.Menu
