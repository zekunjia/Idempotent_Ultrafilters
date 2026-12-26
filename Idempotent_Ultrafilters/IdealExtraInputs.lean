module

public import Idempotent_Ultrafilters.RamseyRecovery
public import Idempotent_Ultrafilters.UniverseEnum

/-! # Distinct inputs to a thinning map

For an internal thinning map on infinite subsets of an infinite set, two
different inputs have outputs with infinite intersection and jointly
cofinal band coverage. The case of identical inputs in the two-path
construction needs only an internal split of their common output.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Words

theorem two_distinct_inputs {M : Set V} (h : TransitiveZF M) (hc : DependentChoice M)
    (hr : RamseyDomain M) {Y : Set ℕ} (my : Y ∈ reals M) (yi : Y.Infinite)
    {g : V} (mg : g ∈ M) (hg : Functional g)
    (sel : ∀ D ∈ reals M, D ⊆ Y → D.Infinite →
      ∃ A ∈ reals M, ZFSet.pair (real D) (real A) ∈ g ∧ A ⊆ D ∧ A.Infinite) :
    ∃ D ∈ reals M, ∃ E ∈ reals M, D ≠ E ∧ D ⊆ Y ∧ E ⊆ Y ∧ D.Infinite ∧ E.Infinite ∧
      ∃ A ∈ reals M, ∃ B ∈ reals M, ZFSet.pair (real D) (real A) ∈ g ∧
        ZFSet.pair (real E) (real B) ∈ g ∧ (A ∩ B).Infinite ∧
        ∃ k, ∀ n : ℕ, k ≤ n → n ∈ reach (band D) A ∪ reach (band E) B := by
  obtain ⟨Z,hz,zy,zi,r⟩ := Ramp.prepare h hc hr mg hg my yi
  have ht (D) (md : D ∈ reals M) (dz : D ⊆ Z) (di : D.Infinite) :
      (selected (Ramp.tab M g Z) D).Infinite := by
    obtain ⟨A,_,ha,ad,ai⟩ := sel D md (dz.trans zy) di
    rwa [r.read h hg md dz di ha ad]
  obtain ⟨D,md,E,me,dz,ez,di,ei,inter,k,cov⟩ :=
    two_inputs h hc hz zi (Ramp.tab_mem h mg hg hz) ht
  obtain ⟨A,ma,ha,ad,ai⟩ := sel D md (dz.trans zy) di
  obtain ⟨B,mb,hb,be,_⟩ := sel E me (ez.trans zy) ei
  rw [r.read h hg md dz di ha ad,r.read h hg me ez ei hb be] at inter cov
  by_cases e : D = E
  · subst E
    have e' := real_inj (hg ha hb)
    subst B
    obtain ⟨W,mw,wa,wi,aw⟩ := internal_split h ma ai
    have wy := wa.trans (ad.trans (dz.trans zy))
    obtain ⟨U,mu,hu,uw,ui⟩ := sel W mw wy wi
    have ne : D ≠ W := by
      rintro rfl
      exact aw ((finite_empty).subset (fun _ hx => (hx.2 (ad hx.1)).elim))
    refine ⟨D,md,W,mw,ne,dz.trans zy,wy,di,wi,A,ma,U,mu,ha,hu,
      ui.mono (subset_inter (uw.trans wa) Subset.rfl),k,fun n hn => ?_⟩
    exact Or.inl ((cov n hn).elim id id)
  · exact ⟨D,md,E,me,e,dz.trans zy,ez.trans zy,di,ei,A,ma,B,mb,ha,hb,inter,k,cov⟩

/-- A common sequence can be chosen internally with coverage starting
at its first entry. The inputs may be constrained to any subreservoir. -/
theorem two_inputs_sequence {M : Set V} (h : TransitiveZF M) (hc : DependentChoice M)
    (hr : RamseyDomain M) {Y Z : Set ℕ} (mz : Z ∈ reals M) (zy : Z ⊆ Y) (zi : Z.Infinite)
    {g : V} (mg : g ∈ M) (hg : Functional g)
    (sel : ∀ D ∈ reals M, D ⊆ Y → D.Infinite →
      ∃ A ∈ reals M, ZFSet.pair (real D) (real A) ∈ g ∧ A ⊆ D ∧ A.Infinite) :
    ∃ D ∈ reals M, ∃ E ∈ reals M, D ≠ E ∧ D ⊆ Z ∧ E ⊆ Z ∧ D.Infinite ∧ E.Infinite ∧
      ∃ A ∈ reals M, ∃ B ∈ reals M, ZFSet.pair (real D) (real A) ∈ g ∧
        ZFSet.pair (real E) (real B) ∈ g ∧ ∃ b, MapCode M b ∧ StrictMono b ∧
          (∀ i, b i ∈ A ∩ B) ∧ ∀ n, b 0 ≤ n → n ∈ reach (band D) A ∪ reach (band E) B := by
  obtain ⟨D,md,E,me,ne,dz,ez,di,ei,A,ma,B,mb,ha,hb,inf,k,cov⟩ :=
    two_distinct_inputs h hc hr mz zi mg hg fun D m d => sel D m (d.trans zy)
  have m := inter_mem_reals h (inter_mem_reals h ma mb) (tail_mem_reals h k)
  have i : (A ∩ B ∩ {n | k ≤ n}).Infinite :=
    (inf.sdiff (finite_Iio k)).mono (show (A ∩ B) \ Iio k ⊆ A ∩ B ∩ {n | k ≤ n} from
      fun _ e => ⟨e.1,Nat.le_of_not_lt e.2⟩)
  obtain ⟨b,hb',sm,ran⟩ := enumerate_real h m i
  have stage (j) : b j ∈ A ∩ B ∩ {n | k ≤ n} := ran ▸ mem_range_self j
  exact ⟨D,md,E,me,ne,dz,ez,di,ei,A,ma,B,mb,ha,hb,b,hb',sm,fun j => (stage j).1,
    fun n hn => cov n (le_trans (stage 0).2 hn)⟩

end Idempotent_Ultrafilters.Universe
