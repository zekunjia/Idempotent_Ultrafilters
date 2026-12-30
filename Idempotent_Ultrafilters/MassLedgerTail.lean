module

public import Idempotent_Ultrafilters.MassContinuity
public import Idempotent_Ultrafilters.MassAtom

/-! # A summable family of ground errors misses every generic eventually -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Filter
open scoped Topology

variable {N : Set V} (d : Space N) {t : ℕ → V}

private theorem volume_join {s u : V} (a : d.Event s) (b : d.Event u) :
    volume d.w (join s u) ≤ volume d.w s + volume d.w u := by
  have e := a.2.inclusion_exclusion b.2 d.model d.alg d.charge (a.meet b).2
    (a.join b).2 (readAt_meet _ _) (readAt_join _ _)
  exact e ▸ le_add_of_nonneg_right ((a.meet b).2.bounds d.model d.alg d.charge).1

/-- The shifted list and all its finite joins are internal. -/
private theorem tail_bound (hc : DependentChoice N) (mt : omegaGraph t ∈ N)
    (ev : ∀ n, d.Event (t n))
    (small : ∀ n, volume d.w (t n) ≤ frac 1 n - frac 1 (n+1)) (k : ℕ) :
    ∃ u, d.Event u ∧ volume d.w u ≤ frac 1 k ∧ ∀ n ≥ k, Below d.w (t n) u := by
  let L := omegaGraph fun i => t (k+i)
  have ml : L ∈ N := omegaGraph_of_term d.model (Diagonal.term d.model mt
    (plus d.model (f := fun _ => k) (Term.param (nat_mem_model d.model k))
      ((first N 0).num d.model)))
  have e (i) : d.Event (readAt L i) := by rw [readAt_graph]; exact ev _
  have seq : omegaGraph (initial d.X L) ∈ N := omegaGraph_of_term d.model
    (initial_term d.model (Term.param d.alg.space) (Term.param ml) ((first N 0).num d.model))
  obtain ⟨u,eu,upper,cv⟩ := continuous_join hc seq (d.initial_event e)
    (fun _ _ h => initial_mono h)
  have budget (n) : volume d.w (initial d.X L n) ≤ frac 1 k - frac 1 (k+n) := by
    induction n with
    | zero => simp [d.charge.empty d.model]
    | succ n ih =>
      rw [d.initial_succ e n]
      apply (d.volume_join (d.initial_event e n) (e n)).trans
      rw [readAt_graph]
      exact (add_le_add ih (small (k+n))).trans (sub_add_sub_cancel _ _ _).le
  refine ⟨u,eu,le_of_tendsto' cv (fun n => (budget n).trans (sub_le_self _ ?_)),?_⟩
  · unfold frac; positivity
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have low : Below d.w (t (k+j)) (initial d.X L (j+1)) := by
    rw [d.initial_succ e j,readAt_graph]
    exact Below.join_right d.model d.charge _ _
  exact low.trans (upper _) d.model d.alg d.charge (ev _).2 (d.initial_event e _).2 eu.2

/-- A single condition in the generic avoids every error past some cutoff. -/
theorem avoid_tail (hc : DependentChoice N) (mt : omegaGraph t ∈ N)
    (ev : ∀ n, d.Event (t n))
    (small : ∀ n, volume d.w (t n) ≤ frac 1 n - frac 1 (n+1))
    {G : Set d.P} (hg : d.site.GroundGeneric G) : ∀ᶠ n in atTop, ¬ d.Hit G (t n) := by
  let F (y : V) := ∃ k : ℕ, ∀ n ≥ k, d.site.refines y (diff (constant d.X) (t n))
  have defn : Definable N fun v : Env 1 => F (v 0) := by
    apply exNat d.model
    apply allNat d.model
    have n := (first N 2).num d.model
    exact (Diagonal.le ((first N 1).num d.model).lift n).imp
      (d.site.test (first N 0).weaken.weaken (diff_term d.model
        (Term.param (constant_mem d.model d.alg.space)) (Diagonal.term d.model mt n)))
  have dense (p : d.P) (_ : p ∈ G) : ∃ r ≤ p, F (d.site.code r) := by
    have ep : d.Event (d.site.code p) := ⟨(d.unpack p).mem,(d.unpack p).stream⟩
    obtain ⟨k,hk⟩ := (tendsto_frac_one.eventually (gt_mem_nhds (d.unpack p).pos)).exists
    obtain ⟨u,eu,b,up⟩ := d.tail_bound hc mt ev small k
    have pos : 0 < volume d.w (diff (d.site.code p) u) := by
      by_contra no
      have le := (below_iff d.model d.alg d.charge ep.2 eu.2).mpr (by
        rwa [(ep.diff eu).2.mass_eq])
      exact (lt_of_le_of_lt b hk).not_ge (le.mono d.model d.alg d.charge ep.2 eu.2)
    obtain ⟨r,er⟩ := d.of_stream (ep.diff eu).1 (ep.diff eu).2 pos
    refine ⟨r,?_,k,fun n hn => ?_⟩
    · change Below d.w (d.site.code r) (d.site.code p)
      rw [er]
      exact Below.diff_left d.model d.charge _ _
    rw [er]
    apply (below_iff d.model d.alg d.charge (ep.diff eu).2 (d.compl_event (ev n)).2).mp
    have a := up n hn
    unfold Below at a ⊢
    refine squeeze_zero (fun i => (d.charge.bounded _ (internal_diff d.model
      ((ep.diff eu).2.at_mem d.model d.alg i)
      ((d.compl_event (ev n)).2.at_mem d.model d.alg i))).1) ?_ a
    intro i
    apply d.charge.mono d.model
      (internal_diff d.model ((ep.diff eu).2.at_mem d.model d.alg i)
        ((d.compl_event (ev n)).2.at_mem d.model d.alg i))
      (internal_diff d.model ((ev n).2.at_mem d.model d.alg i) (eu.2.at_mem d.model d.alg i))
    intro z hz
    simp only [readAt_diff,readAt_constant,ZFSet.mem_sdiff] at hz ⊢
    have := d.alg.sub _ (ep.2.2.1 i) hz.1.1
    tauto
  obtain ⟨p,hp,k,e⟩ := d.site.hit_of_refinable d.model hg defn dense
  exact eventually_atTop.mpr ⟨k,fun n hn => (d.hit_compl hg (ev n)).mp
    ⟨p,hp,(below_iff d.model d.alg d.charge (d.unpack p).stream
      (d.compl_event (ev n)).2).mpr (e n hn)⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
