module

public import Idempotent_Ultrafilters.MassCutoffs
public import Idempotent_Ultrafilters.MassAtom

/-! # Simultaneous finite coverage with a telescoping error budget -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M}

theorem intersection (r : ℕ) {s : ℕ → V} (ev : ∀ i, d.Event (s i))
    (bound : ∀ i, 1 - volume d.w (s i) ≤ frac 1 (r+i) - frac 1 (r+(i+1))) (n : ℕ) :
    ∃ u, d.Event u ∧ 1 - frac 1 r + frac 1 (r+n) ≤ volume d.w u ∧
      ∀ H, d.site.GroundGeneric H → (d.Hit H u ↔ ∀ i < n, d.Hit H (s i)) := by
  induction n with
  | zero =>
    refine ⟨constant d.X,d.constant_event d.alg.univ,?_,?_⟩
    · rw [volume_constant,d.charge.total,Nat.add_zero,sub_add_cancel]
    · intro H hg
      exact iff_of_true (d.hit_total hg) (by simp)
  | succ n ih =>
    obtain ⟨t,ht,vol,hit⟩ := ih
    have a := ev n
    refine ⟨meet t (s n),ht.meet a,?_,?_⟩
    · have u := ht.join a
      have eq := ht.2.inclusion_exclusion a.2 d.model d.alg d.charge
        (ht.meet a).2 u.2 (readAt_meet _ _) (readAt_join _ _)
      linarith [bound n,(u.2.bounds d.model d.alg d.charge).2]
    · intro H hg
      rw [d.hit_meet hg ht a,hit H hg]
      exact ⟨fun e i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (e.1 i)
        (fun h => h.symm ▸ e.2),
        fun e => ⟨fun i hi => e i (hi.trans (Nat.lt_succ_self n)),e n (Nat.lt_succ_self n)⟩⟩

theorem many_options {s : ℕ → V} {p : ℕ → ℕ → d.P}
    (ep : ∀ i j, d.site.code (p i j) = readAt (s i) j) (r : ℕ) {k : ℕ → ℕ}
    (bound : ∀ i, 1 - volume d.w (initial d.X (s i) (k i)) ≤
      frac 1 (r+i) - frac 1 (r+(i+1))) (n : ℕ) :
    ∃ u, d.Event u ∧ 1 - frac 1 r < volume d.w u ∧
      ∀ H, d.site.GroundGeneric H → (d.Hit H u ↔ ∀ i < n, ∃ j < k i, p i j ∈ H) := by
  have ev (i j) : d.Event (readAt (s i) j) := by
    rw [← ep]
    exact ⟨(d.unpack (p i j)).mem,(d.unpack (p i j)).stream⟩
  obtain ⟨u,hu,vol,hit⟩ := intersection (d := d) r
    (s := fun i => initial d.X (s i) (k i)) (fun i => d.initial_event (ev i) (k i)) bound n
  refine ⟨u,hu,lt_of_lt_of_le (lt_add_of_pos_right _ (by unfold frac; positivity)) vol,?_⟩
  intro H hg
  refine (hit H hg).trans (forall_congr' fun i => forall_congr' fun _ => ?_)
  rw [d.hit_initial hg (ev i)]
  exact exists_congr fun j => and_congr_right fun _ => by rw [← ep i j,d.hit_code hg]

end Idempotent_Ultrafilters.Universe.Mass.Space
