module

public import Idempotent_Ultrafilters.BlockBase
import Mathlib.Topology.Algebra.Semigroup

/-!
# A common idempotent for a directed system of finite sums

The tails generate a directed family of clopen subsets of the space of
ultrafilters. Their intersection is closed under addition, since every
summand in a tail can be followed by every sum from some later tail.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

open Filter

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

private theorem from_add {U : Ultrafilter ℕ} (he : U + U = U) : Idempotent U := by
  intro A
  have h := Ultrafilter.eventually_add U U (· ∈ A)
  rw [he] at h
  change (∀ᶠ a in U, a ∈ A) ↔ ∀ᶠ n in U, ∀ᶠ m in U, m + n ∈ A
  exact h.trans (eventually_congr (Eventually.of_forall fun n =>
    eventually_congr (Eventually.of_forall fun m => by rw [Nat.add_comm n m])))

theorem common_idempotent {α : Type} [Nonempty α] (t : α → Set ℕ)
    (hd : Directed (· ⊇ ·) t) (hne : ∀ i, (t i).Nonempty)
    (hadd : ∀ i, ∀ a ∈ t i, ∃ j, ∀ b ∈ t j, a + b ∈ t i) :
    ∃ U : Ultrafilter ℕ, Idempotent U ∧ ∀ i, t i ∈ U := by
  let S (i : α) := {U : Ultrafilter ℕ | t i ∈ U}
  have hc (i : α) : IsClosed (S i) := ultrafilter_isClosed_basic _
  have hS : (⋂ i, S i).Nonempty := by
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S _ _
      (fun i => (hc i).isCompact) hc
    · intro i j
      obtain ⟨k, hi, hj⟩ := hd i j
      exact ⟨k, fun _ hu => mem_of_superset hu hi, fun _ hu => mem_of_superset hu hj⟩
    · intro i
      obtain ⟨n, hn⟩ := hne i
      exact ⟨pure n, hn⟩
  have hs : ∀ U ∈ ⋂ i, S i, ∀ V ∈ ⋂ i, S i, U + V ∈ ⋂ i, S i := by
    intro U hu V hv
    refine Set.mem_iInter.mpr fun i => ?_
    change ∀ᶠ a in (U + V : Ultrafilter ℕ), a ∈ t i
    rw [Ultrafilter.eventually_add]
    filter_upwards [show t i ∈ U from Set.mem_iInter.mp hu i] with a ha
    obtain ⟨j, hj⟩ := hadd i a ha
    exact mem_of_superset (show t j ∈ V from Set.mem_iInter.mp hv j) hj
  obtain ⟨U, hu, he⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left _ hS (isClosed_iInter hc).isCompact hs
  exact ⟨U, from_add he, Set.mem_iInter.mp hu⟩

/-- Any directed system of block sequences admits a single free idempotent
containing every tail. A separate positivity test also covers the empty system. -/
theorem common {ι : Type} {x : ι → ℕ → ℕ} (hb : ∀ i, Block (x i))
    (hd : ∀ i j, ∃ k, Refines (x k) (x i) ∧ Refines (x k) (x j)) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ∀ i n, FS (x i) n ∈ U := by
  let t : Option (ι × ℕ) → Set ℕ
    | none => {a | a ≠ 0}
    | some (i, n) => FS (x i) n
  have hp (p) : t p ⊆ t none := by
    rcases p with _ | ⟨i, n⟩
    · exact Set.Subset.rfl
    · exact fun a ha e => (hb i).nonzero n (e ▸ ha)
  have hdir : Directed (· ⊇ ·) t := by
    rintro (_ | ⟨i, n⟩) (_ | ⟨j, m⟩)
    · exact ⟨none, hp none, hp none⟩
    · exact ⟨some (j, m), hp (some (j, m)), Set.Subset.rfl⟩
    · exact ⟨some (i, n), Set.Subset.rfl, hp (some (i, n))⟩
    · obtain ⟨k, hki, hkj⟩ := hd i j
      obtain ⟨a, ha⟩ := hki n
      obtain ⟨b, hb'⟩ := hkj m
      exact ⟨some (k, max a b),
        (tail_mono (x k) (le_max_left a b)).trans ha,
        (tail_mono (x k) (le_max_right a b)).trans hb'⟩
  have hne (p) : (t p).Nonempty := by
    rcases p with _ | ⟨i, n⟩
    · exact ⟨1, Nat.one_ne_zero⟩
    · exact ⟨_, Hindman.FS.head (Stream'.drop n (x i))⟩
  have hadd : ∀ p, ∀ a ∈ t p, ∃ q, ∀ b ∈ t q, a + b ∈ t p := by
    rintro (_ | ⟨i, n⟩) a ha
    · exact ⟨none, fun b _ => Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero ha) b)⟩
    · obtain ⟨m, hm⟩ := Hindman.FS.add
        (show Hindman.FS (Stream'.drop n (x i)) a from ha)
      refine ⟨some (i, n + m), fun b h => hm b ?_⟩
      exact (congrArg (fun a : Stream' ℕ => Hindman.FS a b) (Stream'.drop_drop m n (x i))).symm ▸
        (show Hindman.FS (Stream'.drop (n + m) (x i)) b from h)
  obtain ⟨U, hi, hu⟩ := common_idempotent t hdir hne hadd
  refine ⟨U, ?_, hi, fun i n => hu (some (i, n))⟩
  intro n hn
  obtain ⟨a, ha, hpos, hdvd⟩ :=
    Ultrafilter.nonempty_of_mem (inter_mem hn (inter_mem (hu none) (hi.multiples (Nat.succ_pos n))))
  change a = n at ha
  subst a
  exact Nat.not_succ_le_self n (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd)

end Idempotent_Ultrafilters.Blocks
