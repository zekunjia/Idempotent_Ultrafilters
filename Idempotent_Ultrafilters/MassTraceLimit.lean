module

public import Idempotent_Ultrafilters.MassLimit

/-! # Ultralimits of charges with an internal trace -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter Set
open scoped Topology

noncomputable def ulim (u : Ultrafilter V) (f : V → ℝ) : ℝ := limUnder u.toFilter f

variable {u : Ultrafilter V} {f g : V → ℝ}

/-- Boundedness is needed only on a member of the ultrafilter. -/
theorem tendsto_ulim (bd : ∀ᶠ i in u, f i ∈ Icc (0 : ℝ) 1) :
    Tendsto f u.toFilter (𝓝 (ulim u f)) := by
  obtain ⟨x,_,t⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (u.map f) bd
  exact tendsto_nhds_limUnder ⟨x,t⟩

theorem ulim_mem (bd : ∀ᶠ i in u, f i ∈ Icc (0 : ℝ) 1) :
    ulim u f ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_ulim bd) bd

theorem ulim_congr (e : ∀ᶠ i in u, f i = g i) : ulim u f = ulim u g :=
  congrArg Filter.lim (Filter.map_congr e)

theorem ulim_eq_const {c : ℝ} (e : ∀ᶠ i in u, f i = c) : ulim u f = c :=
  (tendsto_nhds_of_eventually_eq e).limUnder_eq

theorem ulim_le (bf : ∀ᶠ i in u, f i ∈ Icc (0 : ℝ) 1)
    (bg : ∀ᶠ i in u, g i ∈ Icc (0 : ℝ) 1) (e : ∀ᶠ i in u, f i ≤ g i) :
    ulim u f ≤ ulim u g :=
  le_of_tendsto_of_tendsto (tendsto_ulim bf) (tendsto_ulim bg) e

theorem ulim_add (bf : ∀ᶠ i in u, f i ∈ Icc (0 : ℝ) 1)
    (bg : ∀ᶠ i in u, g i ∈ Icc (0 : ℝ) 1) :
    ulim u (fun i => f i + g i) = ulim u f + ulim u g :=
  ((tendsto_ulim bf).add (tendsto_ulim bg)).limUnder_eq

theorem Cut.ulim {M : Set V} {k : ℕ} {w : Env k → V → ℝ}
    (c : Cut M (fun v : Env (k+1) => w (drop v) (v 0)))
    (tr : Trace M u.toFilter) (h : TransitiveZF M)
    (bd : ∀ v, (∀ i, v i ∈ M) → ∀ᶠ t in u, w v t ∈ Icc (0 : ℝ) 1) :
    Cut M (fun v => Mass.ulim u (w v)) :=
  c.limit tr h fun v hv => tendsto_ulim (bd v hv)

end Idempotent_Ultrafilters.Universe.Mass
