module

public import Idempotent_Ultrafilters.MassCut
public import Idempotent_Ultrafilters.UniverseSetTerms

/-! # Internal tests for comparisons at a filter limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter
open scoped Topology

/-- The actual limit is external. The filter's decisions about coded
subsets of one support have an internal trace. -/
structure Trace (M : Set V) (u : Filter V) : Prop where
  coded : ∃ F ∈ M, ∃ U ∈ M, (∀ᶠ i in u, i ∈ F) ∧
    ∀ T ∈ M, T ⊆ F → (T ∈ U ↔ ∀ᶠ i in u, i ∈ T)

variable {k : ℕ} {u : Filter V} {f : V → ℝ} {x a : ℝ}

theorem Trace.test (tr : Trace M u) (h : TransitiveZF M) (P : Env k → V → Prop)
    (d : Definable M fun v : Env (k+1) => P (drop v) (v 0)) :
    Definable M fun v => ∀ᶠ i in u, P v i := by
  obtain ⟨F,hF,U,hU,ev,test⟩ := tr.coded
  have t := (Term.param hF).comprehend h P d
  apply (t.mem (Term.param hU)).congr
  intro v hv
  rw [test _ (t.closed v hv) (fun _ hy => (ZFSet.mem_sep.mp hy).1)]
  exact ⟨fun g => g.mono fun _ hy => (ZFSet.mem_sep.mp hy).2,
    fun g => (ev.and g).mono fun _ hy => ZFSet.mem_sep.mpr hy⟩

theorem lt_limit [NeBot u] (ha : 0 ≤ a) (e : Tendsto f u (𝓝 x)) :
    a < x ↔ ∃ i j, a < frac i j ∧ ∀ᶠ t in u, frac i j < f t := by
  constructor
  · intro lt
    obtain ⟨i,j,h₁,h₂⟩ := between ha lt
    exact ⟨i,j,h₁,e.eventually (lt_mem_nhds h₂)⟩
  · rintro ⟨i,j,lt,ev⟩
    exact lt_of_lt_of_le lt (ge_of_tendsto e (ev.mono fun _ hy => hy.le))

theorem Cut.fiber {l : ℕ} {w : Env k → V → ℝ}
    (c : Cut M (fun v : Env (k+1) => w (drop v) (v 0))) (σ : Fin k → Fin l) :
    Cut M (fun v : Env (l+1) => w (drop v ∘ σ) (v 0)) := by
  let τ : Fin (k+1) → Fin (l+1) := Fin.cons 0 (fun i => (σ i).succ)
  have r := c.reindex τ
  convert r using 1
  funext v
  have e : drop (v ∘ τ) = drop v ∘ σ := by
    funext i
    change v (τ i.succ) = _
    simp only [τ,Fin.cons_succ]
    rfl
  rw [e]
  rfl

theorem Cut.limit {w : Env k → V → ℝ} {g : Env k → ℝ} [NeBot u]
    (c : Cut M (fun v : Env (k+1) => w (drop v) (v 0)))
    (tr : Trace M u) (h : TransitiveZF M)
    (t : ∀ v, (∀ i, v i ∈ M) → Tendsto (w v) u (𝓝 (g v))) :
    Cut M g where
  nonneg v hv := by
    obtain ⟨F,mF,_,_,ev,_⟩ := tr.coded
    apply ge_of_tendsto (t v hv)
    filter_upwards [ev] with x hx
    have e := c.nonneg (Fin.cons x v) (Definable.cons_mem (h.transitive mF hx) hv)
    simpa only [drop_cons,Fin.cons_zero] using e
  lower {l} σ i j hi hj := by
    have test : Definable M fun v =>
        ∃ a b, frac (i v) (j v) < frac a b ∧ ∀ᶠ x in u, frac a b < w (v ∘ σ) x := by
      apply exNat h
      apply exNat h
      have a := ((first M l).num h).lift
      have b := (first M (l+1)).num h
      apply ((fraction h hi.lift.lift hj.lift.lift).lt (fraction h a b) h).and
      apply tr.test h
      exact (c.fiber (fun m => (σ m).succ.succ)).lower id a.lift b.lift
    apply test.congr
    intro v hv
    exact (lt_limit (by unfold frac; positivity) (t _ (fun i => hv (σ i)))).symm

end Idempotent_Ultrafilters.Universe.Mass
