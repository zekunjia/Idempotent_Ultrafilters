module

public import Idempotent_Ultrafilters.MassLimit

/-! # Internal traces of numerical tails -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter

theorem nat_trace (h : TransitiveZF M) :
    Trace M (Filter.map nat (atTop : Filter ℕ)) := by
  obtain ⟨P,mp,ep⟩ := h.power _ h.infinity
  have d : Definable M fun v : Env 1 =>
      ∃ n : ℕ, ∀ i : ℕ, n ≤ i → nat i ∈ v 0 := by
    apply exNat h
    apply allNat h
    have i := (first M 2).num h
    exact (Diagonal.le ((first M 1).num h).lift i).imp
      (i.mem (first M 0).weaken.weaken)
  obtain ⟨U,mu,eu⟩ := d.separate h mp
  refine ⟨_,h.infinity,U,mu,?_,?_⟩
  · exact eventually_map.mpr (Eventually.of_forall nat_mem_omega)
  · intro T mt st
    rw [eu,and_iff_right ((ep T).mpr ⟨mt,st⟩),eventually_map,eventually_atTop]

theorem Cut.seq_limit {k : ℕ} {w : Env k → ℕ → ℝ} {g : Env k → ℝ}
    (h : TransitiveZF M)
    (c : Cut M (fun v : Env (k+1) => w (drop v) (num (v 0))))
    (t : ∀ v, (∀ i, v i ∈ M) → Tendsto (w v) atTop (nhds (g v))) :
    Cut M g := by
  apply Cut.limit (w := fun v i => w v (num i)) c (nat_trace h) h
  intro v hv
  rw [tendsto_map'_iff]
  simpa only [Function.comp_def,num_nat] using t v hv

open scoped Classical in
theorem Cut.restrict {k : ℕ} {w : Env k → ℝ} {P : Env k → Prop}
    (c : Cut M w) (p : Definable M P) :
    Cut M fun v => if P v then w v else 0 where
  nonneg v hv := by split <;> [exact c.nonneg _ hv; exact le_rfl]
  lower σ i j hi hj := by
    apply ((p.reindex σ).and (c.lower σ hi hj)).congr
    intro v _
    have nn : 0 ≤ frac (i v) (j v) := by unfold frac; positivity
    by_cases e : P (v ∘ σ) <;> simp [e,not_lt.mpr nn]

end Idempotent_Ultrafilters.Universe.Mass
