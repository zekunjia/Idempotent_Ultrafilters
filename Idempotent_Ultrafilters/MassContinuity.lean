module

public import Idempotent_Ultrafilters.MassInitial

/-! # Continuity of volume along coded increasing families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Filter
open scoped Topology symmDiff

variable {M : Set V} {d : Space M} {s a : ℕ → V}

/-- Choose approximants in the ground algebra at the indicated precision,
using only the internal list of streams and dependent choice. -/
private theorem diagonal (hc : DependentChoice M) (ms : omegaGraph s ∈ M)
    (ev : ∀ n, d.Event (s n)) :
    ∃ a : ℕ → V, omegaGraph a ∈ M ∧ ∀ n, a n ∈ d.C ∧
      gap d.w (s n) (constant (a n)) < frac 1 n ∧
      gap d.w (constant (a n)) (s n) < frac 1 n := by
  let P (n : ℕ) (z : V) := z ∈ d.C ∧
    mass d.C d.w (diff (s n) (constant z)) < frac 1 n ∧
    mass d.C d.w (diff (constant z) (s n)) < frac 1 n
  have h := d.model
  have defn : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    have i := (first M 1).num h
    have z := Term.var M (1 : Fin 2)
    have u := Diagonal.term h ms i
    have c := constant_term h z
    have b := Cut.fraction h (i := fun _ => 1) (Term.param (nat_mem_model h 1)) i
    exact (z.mem (Term.param d.alg.family)).and
      (((mass_internal h d.alg d.charge (diff_term h u c)).lt b h).and
        ((mass_internal h d.alg d.charge (diff_term h c u)).lt b h))
  have eq (n : ℕ) (z : V) (mz : z ∈ d.C) :
      P n z ↔ gap d.w (s n) (constant z) < frac 1 n ∧
        gap d.w (constant z) (s n) < frac 1 n := by
    have c := constant_stream h d.alg d.charge mz
    unfold P
    rw [and_iff_right mz,((ev n).2.diff c h d.alg d.charge).mass_eq,
      (c.diff (ev n).2 h d.alg d.charge).mass_eq]
    rfl
  have ex (n : ℕ) : ∃ z ∈ M, P n z := by
    have u := (ev n).2
    have pos : 0 < frac 1 n := by unfold frac; positivity
    obtain ⟨i,f,g⟩ := (((u.diff_constant h d.alg d.charge).eventually (gt_mem_nhds pos)).and
      ((u.constant_diff h d.alg d.charge).eventually (gt_mem_nhds pos))).exists
    exact ⟨_,u.at_mem h d.alg i,(eq n _ (u.2.1 i)).mpr ⟨f,g⟩⟩
  obtain ⟨a,ma,ok⟩ := choose_sequence h hc defn ex
  exact ⟨a,ma,fun n => ⟨(ok n).1,(eq n _ (ok n).1).mp (ok n)⟩⟩

private theorem gap_approx {t u y z : V} (ht : d.Event t) (hu : d.Event u)
    (hy : y ∈ d.C) (hz : z ∈ d.C) :
    d.w (y \ z) ≤ gap d.w (constant y) t + gap d.w t u +
      gap d.w u (constant z) := by
  have cy := constant_stream d.model d.alg d.charge hy
  have cz := constant_stream d.model d.alg d.charge hz
  rw [← gap_constant d.w y z]
  exact (gap_triangle d.model d.alg d.charge cy hu.2 cz).trans
    (add_le_add (gap_triangle d.model d.alg d.charge cy ht.2 hu.2) le_rfl)

private theorem stable (ev : ∀ n, d.Event (s n))
    (inc : ∀ n m, n ≤ m → ∀ i, readAt (s n) i ⊆ readAt (s m) i)
    (app : ∀ n, a n ∈ d.C ∧ gap d.w (s n) (constant (a n)) < frac 1 n ∧
      gap d.w (constant (a n)) (s n) < frac 1 n) :
    Stream d.C d.w (omegaGraph a) := by
  refine ⟨congrArg omegaGraph (funext fun i => (readAt_graph a i).symm),
    fun i => by rw [readAt_graph]; exact (app i).1,?_⟩
  intro k
  have pos : 0 < frac 1 k / 6 := by unfold frac; positivity
  have tail := sandwich_tail d.model d.alg d.charge (fun i => (ev i).2) inc pos
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_frac_one.eventually (gt_mem_nhds pos)).and tail)
  have err (i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) : d.w (a i \ a j) < frac 1 k / 2 := by
    have bound : gap d.w (s i) (s j) ≤ frac 1 k / 6 := by
      rcases le_total i j with e|e
      · rw [(gap_zero_iff d.model d.alg d.charge (ev i).2 (ev j).2).mpr
          (Below.of_subset d.model d.charge (inc i j e))]
        exact pos.le
      · exact le_of_tendsto (gap_tendsto d.model d.alg d.charge (ev i).2 (ev j).2)
          (((hn j hj).2 i e).mono fun _ t => t.le)
    refine lt_of_le_of_lt (gap_approx (ev i) (ev j) (app i).1 (app j).1) ?_
    linarith [(app i).2.2,(app j).2.1,(hn i hi).1,(hn j hj).1]
  have inside (i) := d.model.transitive d.alg.family (app i).1
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [readAt_graph,readAt_graph,d.charge.symm_eq d.model (inside i) (inside j)]
  linarith [err i j hi hj,err j i hj hi]

private theorem gap_lower {u v : V} (hu : Stream d.C d.w u) (hv : Stream d.C d.w v) :
    volume d.w u - volume d.w v ≤ gap d.w u v := by
  rw [gap_join d.model d.alg d.charge hu hv]
  exact sub_le_sub ((Below.join_left d.model d.charge u v).mono
    d.model d.alg d.charge hu (hu.join hv d.model d.alg d.charge)) le_rfl

/-- The upper bound belongs to the same model and realizes the limiting
volume. No closure of that model under external countable unions is used. -/
theorem continuous_join (hc : DependentChoice M) (ms : omegaGraph s ∈ M)
    (ev : ∀ n, d.Event (s n))
    (inc : ∀ n m, n ≤ m → ∀ i, readAt (s n) i ⊆ readAt (s m) i) :
    ∃ u, d.Event u ∧ (∀ n, Below d.w (s n) u) ∧
      Tendsto (fun n => volume d.w (s n)) atTop (𝓝 (volume d.w u)) := by
  obtain ⟨a,ma,g⟩ := diagonal hc ms ev
  have u := stable ev inc g
  have c (n) := constant_stream d.model d.alg d.charge (g n).1
  refine ⟨_,⟨ma,u⟩,?_,?_⟩
  · intro n
    apply (gap_zero_iff d.model d.alg d.charge (ev n).2 u).mp
    apply le_antisymm _ (gap_nonneg d.model d.alg d.charge (ev n).2 u)
    have tv := u.constant_diff d.model d.alg d.charge
    simp only [readAt_graph] at tv
    have e := tendsto_frac_one.add tv
    rw [zero_add] at e
    apply ge_of_tendsto e
    filter_upwards [eventually_ge_atTop n] with i hi
    have z := (gap_zero_iff d.model d.alg d.charge (ev n).2 (ev i).2).mpr
      (Below.of_subset d.model d.charge (inc n i hi))
    have le := gap_triangle d.model d.alg d.charge (ev n).2 (ev i).2 (c i)
    rw [z,zero_add] at le
    exact (gap_triangle d.model d.alg d.charge (ev n).2 (c i) u).trans
      (add_le_add (le.trans (g i).2.1.le) le_rfl)
  · have t := u.tendsto d.model d.alg d.charge
    simp only [readAt_graph] at t
    have lo := t.sub tendsto_frac_one
    have hi := t.add tendsto_frac_one
    rw [sub_zero] at lo
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    · intro n
      have b := gap_lower (d := d) (c n) (ev n).2
      rw [volume_constant] at b
      linarith [(g n).2.2]
    · intro n
      have b := gap_lower (d := d) (ev n).2 (c n)
      rw [volume_constant] at b
      linarith [(g n).2.1]

end Idempotent_Ultrafilters.Universe.Mass.Space
