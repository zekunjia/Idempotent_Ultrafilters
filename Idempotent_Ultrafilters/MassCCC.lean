module

public import Idempotent_Ultrafilters.MassCutCode
public import Idempotent_Ultrafilters.SampleCardCCC

/-! # Internal countability from finite antichain bounds

Thresholds are coded by rational comparisons in the model. The proof
uses only finite sums and positivity, without an ambient probability
space or countable additivity of the weights.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Set Mass

variable {M : Set V} {I : Type} [Preorder I] (S : Site M I) {w : V → ℝ}

/-- The sum bound gives a uniform bound on the size of finite antichains
above the threshold, independently of any coding assumption. -/
theorem mass_level_bound {n : ℕ} {s : Finset I}
    (level : ∀ p ∈ s, frac 1 n ≤ w (S.code p))
    (sum : ∑ p ∈ s, w (S.code p) ≤ 1) : s.card ≤ n + 1 := by
  have le : ∑ _p ∈ s, frac 1 n ≤ 1 := (Finset.sum_le_sum level).trans sum
  rw [Finset.sum_const,nsmul_eq_mul,frac,Nat.cast_one,mul_one_div,div_le_one (by positivity)] at le
  exact_mod_cast le

theorem ccc_of_mass (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : Mass.Internal M w) (pos : ∀ p, 0 < w (S.code p))
    (bound : ∀ s : Finset I, (s : Set I).Pairwise (fun p q => ¬ Together p q) →
      ∑ p ∈ s, w (S.code p) ≤ 1) :
    ∀ A, S.MaximalFamily A → SmallSet M (S.labels A) := by
  let R (x y : V) := frac 1 (num y) < w x
  have d : Definable M (fun v : Env 2 => R (v 0) (v 1)) :=
    (hw (first M 1)).lower id (i := fun _ => 1)
      (Term.param (nat_mem_model h 1)) ((first M 0).num h).lift
  obtain ⟨L,ml,el⟩ := relation_set h S.inside h.infinity (R := R) d
  have test (p : I) (n : ℕ) : ZFSet.pair (S.code p) (nat n) ∈ L ↔ frac 1 n < w (S.code p) := by
    rw [el]
    constructor
    · rintro ⟨x,_,y,_,r,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      simpa only [R,num_nat] using r
    · exact fun e => ⟨_,S.point p,_,nat_mem_omega n,by simpa only [R,num_nat],rfl⟩
  apply S.ccc_of_levels h hc ml
  · intro p
    obtain ⟨n,en⟩ := exists_nat_one_div_lt (pos p)
    exact ⟨n,(test p n).mpr (by simpa only [frac,Nat.cast_one] using en)⟩
  · intro n A apart level
    by_contra inf
    obtain ⟨s,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf (n + 2)
    have le := S.mass_level_bound
      (fun p hp => ((test p n).mp (level p (sub hp))).le) (bound s (apart.mono sub))
    exact (Nat.not_succ_le_self _ (card ▸ le : n + 2 ≤ n + 1))

end Idempotent_Ultrafilters.Universe.Site
