module

public import Idempotent_Ultrafilters.UniverseMaps
public import Idempotent_Ultrafilters.RawAlignment

/-!
# Freeness of both binary marginals over the internal real domain

The finite pigeonhole argument takes place entirely among internal sets.
A residue class can be written as the range of an internal affine map.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open Idempotent_Ultrafilters.Binary

variable {M : Set V} {U : Mixed.Family}

theorem free_avoid (hu : Mixed.FreeOn (reals M) U)
    (F : ℕ → Set ℕ) (k : ℕ) (hr : ∀ i < k, F i ∈ reals M)
    (hn : ∀ i < k, F i ∉ U) :
    ∃ C ∈ U, ∀ x ∈ C, ∀ i < k, x ∉ F i := by
  induction k with
  | zero => exact ⟨_,hu.univ,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨C,hc,he⟩ := ih (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      (fun i hi => hn i (Nat.lt_succ_of_lt hi))
    have hf := (hu.either _ (hr k (Nat.lt_succ_self _))).resolve_left (hn k (Nat.lt_succ_self _))
    refine ⟨_,hu.inter hc hf,?_⟩
    intro x hx i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact he x hx.1 i h
    · exact hx.2

theorem residue_real (h : TransitiveZF M) {d i : ℕ} (hi : i < d) :
    {n | n % d = i} ∈ reals M := by
  have hf : Unary M (fun k => i + d * k) := by
    intro l k hk
    have di : Number M (fun _ : Env l => d) := Term.param (nat_mem_model h d)
    have ii : Number M (fun _ : Env l => i) := Term.param (nat_mem_model h i)
    exact plus h ii (times h di hk)
  have eq : {n | n % d = i} = Set.range (fun k => i + d * k) := by
    ext n
    constructor
    · intro e
      change n % d = i at e
      exact ⟨n / d,by rw [← e]; exact Nat.mod_add_div n d⟩
    · rintro ⟨k,rfl⟩
      exact (Nat.add_mul_mod_self_left i d k).trans (Nat.mod_eq_of_lt hi)
  rw [eq]
  exact ranged h (Unary.graph_mem hf h)

theorem multiple_mem (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hi : Mixed.IdempotentOn (reals M) U) {d : ℕ} (hd : 0 < d) :
    {m : ℕ | d ∣ m} ∈ U := by
  have he : ∃ i < d, {m | m % d = i} ∈ U := by
    by_contra! hn
    obtain ⟨C,hc,hc'⟩ := free_avoid hu (fun i => {m | m % d = i}) d
      (fun _ hlt => residue_real h hlt) hn
    obtain ⟨m,hm,_⟩ := free_disjoint hu hc hu.univ
    exact hc' m hm _ (Nat.mod_lt _ hd) rfl
  obtain ⟨i,hit,hc⟩ := he
  have hr := (hi _ (residue_real h hit)).mp hc
  have hm : {m : ℕ | d ∣ m} ∈ reals M := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using residue_real h hd
  apply hu.upward hr hm
  intro n hn
  obtain ⟨m,hmi,hmn⟩ := free_disjoint hu hc hn
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' m
  rw [Nat.add_zero]
  exact Eq.trans hmn (Eq.symm hmi)

theorem low_free (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hi : Mixed.IdempotentOn (reals M) U) :
    Mixed.FreeOn (reals M) (pushFamily M low U) := by
  apply push_free h hu (low_mem h)
  intro k hk
  have hm := multiple_mem h hu hi (d := 2 ^ (k + 1)) (Nat.pow_pos (by decide))
  obtain ⟨m,he,hp,hd⟩ := free_disjoint hu hk (hu.inter (positive_numbers h hu) hm)
  change low m = k at he
  have ht := (pow_dvd_iff (Nat.ne_of_gt hp)).mp hd
  rw [he] at ht
  exact Nat.not_succ_le_self k ht

theorem high_free (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U) :
    Mixed.FreeOn (reals M) (pushFamily M high U) := by
  apply push_free h hu (high_mem h)
  intro k hk
  have hs (i : ℕ) : ({i} : Set ℕ) ∈ reals M := by
    have eq : ({i} : Set ℕ) = {j | i ≤ j} \ {j | i+1 ≤ j} := by ext j; simp; omega
    rw [eq]
    exact diff_real h (tail_mem_reals h i) (tail_mem_reals h _)
  obtain ⟨C,hc,he⟩ := free_avoid hu (fun i => {i}) (2 ^ (k+1))
    (fun i _ => hs i) (fun i _ => hu.free i)
  obtain ⟨m,hm,hm'⟩ := free_disjoint hu hk hc
  change high m = k at hm
  subst k
  exact he m hm' m (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m) rfl

end Idempotent_Ultrafilters.Universe
