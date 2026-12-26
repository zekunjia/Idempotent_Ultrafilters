module

public import Idempotent_Ultrafilters.MassApprox

/-! # Stability of approximants to a directed upper hull -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology

@[simp] theorem gap_constant (w : V → ℝ) (x y : V) :
    gap w (constant x) (constant y) = w (x \ y) := by
  have e : diff (constant x) (constant y) = constant (x \ y) := by
    unfold diff
    simp only [readAt_constant]
    rfl
  rw [gap,e,volume_constant]

theorem tendsto_frac_one : Tendsto (fun n => frac 1 n) atTop (𝓝 0) := by
  simpa only [frac,Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

namespace Space.UpperHull

variable {M : Set V} {d : Space M} {A U : V} {a : ℕ → V}

theorem gap_le (e : d.UpperHull A U) (hnear : ∀ n, d.Near U n (a n)) (n m : ℕ) :
    gap d.w (constant (a n)) (constant (a m)) ≤ frac 1 n + frac 1 m := by
  obtain ⟨s,hs,lo⟩ := (hnear n).2.2
  have c (i) := constant_stream d.model d.alg d.charge (hnear i).1
  exact (gap_triangle d.model d.alg d.charge (c n) ((e s).mp hs).1.2 (c m)).trans
    (add_le_add lo.le ((hnear m).2.1 s hs).le)

theorem stream (e : d.UpperHull A U) (hnear : ∀ n, d.Near U n (a n)) :
    Stream d.C d.w (omegaGraph a) := by
  refine ⟨congrArg omegaGraph (funext fun i => (readAt_graph a i).symm),
    fun i => by rw [readAt_graph]; exact (hnear i).1,?_⟩
  intro k
  have pos : 0 < frac 1 k / 4 := by unfold frac; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (tendsto_frac_one.eventually (gt_mem_nhds pos))
  refine ⟨n,fun i hi j hj => ?_⟩
  have mem (l) := d.model.transitive d.alg.family (hnear l).1
  rw [readAt_graph,readAt_graph,d.charge.symm_eq d.model (mem i) (mem j)]
  have g := e.gap_le hnear i j
  have f := e.gap_le hnear j i
  rw [gap_constant] at g f
  linarith [hn i hi,hn j hj]

end Space.UpperHull

end Idempotent_Ultrafilters.Universe.Mass
