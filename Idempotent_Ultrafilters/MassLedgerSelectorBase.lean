module

public import Idempotent_Ultrafilters.MassLedgerChart
public import Idempotent_Ultrafilters.LawBorelSelector

/-! # Recognizing constant ledger rows and their answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family}

set_option synthInstance.maxSize 512

namespace Registry.Chart

open Indexing

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))} (c : Chart h₀ hc₀ ν)

def Reads (a u : V) := ∀ n,
  let x := c.row a n
  c.model.stage.site.refines x u ∧ c.model.stage.site.refines u x

/-- Both directions of refinement are tested inside the smaller model.
This relation works uniformly for all subsequent outer listings. -/
theorem relation :
    ∃ B ∈ N, ∀ a : Member (carrier h₀), ∀ u, c.model.stage.Event u →
      (ZFSet.pair a.val u ∈ B ↔ c.Reads a.val u) := by
  have t : Definable N fun w : Env 2 => c.Reads (w 0) (w 1) := by
    apply allNat h₀
    have x := c.row_term (first N 1).weaken ((first N 2).num h₀)
    have y := (Term.var N (1 : Fin 2)).weaken
    exact (c.model.stage.site.test x y).and (c.model.stage.site.test y x)
  obtain ⟨B,mB,e⟩ := relation_set h₀ (mem h₀) c.model.events_mem (R := c.Reads) t
  refine ⟨B,mB,fun a u hu => ?_⟩
  rw [e]
  constructor
  · rintro ⟨i,_,j,_,f,q⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp q
    exact f
  exact fun f => ⟨_,a.property,_,(c.model.mem_events u).mpr hu,f,rfl⟩

theorem test_flat (t : Member (carrier h₀)) (m : ℕ) (y : Signals N (carrier h₀)) :
    (circuit h₀).test (origin h₀) t m (flatten h₀ y) =
      (circuit h₀).test (origin h₀) t m y := by
  have look (a : V) : Syntax.lookup (origin h₀) (flatten h₀ y) a =
      Syntax.lookup (origin h₀) y a := by
    unfold Syntax.lookup
    split <;> rfl
  have args : (circuit h₀).arguments (origin h₀) t (flatten h₀ y) =
      (circuit h₀).arguments (origin h₀) t y :=
    Prod.ext rfl (funext fun _ => look _)
  rw [Syntax.test,args]
  rfl

/-- A single return at the origin suffices for a constant row. -/
theorem answer_match (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    (t : Member (carrier h₀)) :
    ∀ᵐ y ∂c.z.law.toMeasure, ∃ m, (circuit h₀).test (origin h₀) t m (c.z.raw y) =
      c.z.raw y (.inr (origin h₀,t)) := by
  let A (y : Signals N (carrier h₀)) := ∃ m, (circuit h₀).test (origin h₀) t m y =
    y (.inr (origin h₀,t))
  have a : MeasurableSet {y | A y} := by
    simp only [A,ofPred_exists]
    exact MeasurableSet.iUnion fun m => measurableSet_eq_fun
      ((circuit h₀).test_measurable (origin h₀) t m) (measurable_pi_apply _)
  have e : ∀ᵐ x ∂(c.z.law.map c.z.raw).toMeasure, A x := by
    rw [c.projected]
    apply (ae_map_iff (flatten_measurable h₀).aemeasurable a).mpr
    have recurs : (circuit h₀).Recurs ν v := (indexing h₀).recurs h₀ r
    filter_upwards [recurs univ hu {(origin h₀,t)}] with y hy
    obtain ⟨m,_,hm⟩ := hy.nonempty
    refine ⟨m,?_⟩
    rw [test_flat]
    exact hm (origin h₀,t) (Finset.mem_singleton_self _)
  exact ae_of_ae_map c.z.raw_measurable.aemeasurable e

theorem answer_reads (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    (t : Member (carrier h₀)) (p : c.model.stage.P)
    (e : c.Reads t.val (c.model.stage.site.code p)) :
    ∀ᵐ y ∂c.z.law.toMeasure, c.z.raw y (.inr (origin h₀,t)) = true ↔ p ∈ c.z.filter y := by
  have same (m : ℕ) : ∀ᵐ y ∂c.z.law.toMeasure,
      (circuit h₀).test (origin h₀) t m (c.z.raw y) = true ↔ p ∈ c.z.filter y := by
    have a := c.row_meaning t m
    have b := c.z.observed p
    have ab := (below_iff h₀ c.model.stage.alg c.charge a.event.2 b.event.2).mpr (e m).1
    have ba := (below_iff h₀ c.model.stage.alg c.charge b.event.2 a.event.2).mpr (e m).2
    exact eventuallySubset_antisymm_iff.mpr ⟨a.below b ab,b.below a ba⟩
  filter_upwards [c.answer_match r hu t,ae_all_iff.mpr same] with y ret eq
  obtain ⟨m,em⟩ := ret
  rw [← em]
  exact eq m

end Registry.Chart

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
