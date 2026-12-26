module

public import Idempotent_Ultrafilters.MassApproxStable
public import Idempotent_Ultrafilters.MassApproxCode
public import Idempotent_Ultrafilters.MassHullCode

/-! # Optimality of convergent envelope approximations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

open Filter
open scoped Topology

theorem UpperHull.optimal (e : d.UpperHull A U) (ok : ∀ t ∈ A, d.Event t)
    {a : ℕ → V} (p : ∀ n, d.Near U n (a n))
    (ev : d.Event (omegaGraph a)) : d.Least A (omegaGraph a) := by
  have c (i) := constant_stream d.model d.alg d.charge (p i).1
  have lo : Tendsto (fun i => gap d.w (constant (a i)) (omegaGraph a)) atTop (𝓝 0) := by
    simpa only [gap,readAt_graph] using ev.2.constant_diff d.model d.alg d.charge
  have hi : Tendsto (fun i => gap d.w (omegaGraph a) (constant (a i))) atTop (𝓝 0) := by
    simpa only [gap,readAt_graph] using ev.2.diff_constant d.model d.alg d.charge
  refine ⟨ev,?_,?_⟩
  · intro t ht
    have b := (ok t ht).2
    apply (gap_zero_iff d.model d.alg d.charge b ev.2).mp
    refine le_antisymm ?_ (gap_nonneg d.model d.alg d.charge b ev.2)
    have g := tendsto_frac_one.add lo
    rw [zero_add] at g
    apply ge_of_tendsto g
    exact Eventually.of_forall fun i =>
      (gap_triangle d.model d.alg d.charge b (c i) ev.2).trans
        (add_le_add ((p i).2.1 _ (e.includes ok ht)).le le_rfl)
  · intro t et ub
    apply (gap_zero_iff d.model d.alg d.charge ev.2 et.2).mp
    refine le_antisymm ?_ (gap_nonneg d.model d.alg d.charge ev.2 et.2)
    have g := hi.add tendsto_frac_one
    rw [zero_add] at g
    apply ge_of_tendsto g
    apply Eventually.of_forall
    intro i
    obtain ⟨s,hs,close⟩ := (p i).2.2
    obtain ⟨es,small⟩ := (e s).mp hs
    have tri := gap_triangle d.model d.alg d.charge (c i) es.2 et.2
    rw [(gap_zero_iff d.model d.alg d.charge es.2 et.2).mpr (small _ et ub),add_zero] at tri
    exact (gap_triangle d.model d.alg d.charge ev.2 (c i) et.2).trans
      (add_le_add le_rfl (tri.trans close.le))

/-- Every internal set of streams admits a supremum, unique up to
mutual refinement. There is no external enumeration in the conclusion. -/
theorem supremum (d : Space M) (hc : DependentChoice M)
    (ma : A ∈ M) (ok : ∀ t ∈ A, d.Event t) : ∃ s, d.Least A s := by
  obtain ⟨U,mu,e⟩ := d.upperHull ma ok
  obtain ⟨a,ha,p⟩ := e.sequence mu hc
  exact ⟨_,e.optimal ok p ⟨ha,e.stream p⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
