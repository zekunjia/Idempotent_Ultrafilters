module

public import Idempotent_Ultrafilters.MassLedgerIndex
public import Idempotent_Ultrafilters.MassLedgerTransfer

/-! # Child-closed lists with repeated addresses and repeated terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Indexing

variable (a : Indexing N B) (h : TransitiveZF N)
    {μ : ProbabilityMeasure (Signals N B)} {C : Listing} {s : ℕ → Member B}

/-- Copies of one random variable at different addresses denote the
same answer. This is automatic for a law indexed by terms. -/
def Coherent (μ : ProbabilityMeasure (Signals N B)) :=
  ∀ᵐ y ∂μ.toMeasure, ∀ g : Member (masks N), ∀ i j : Member B, a.term i = a.term j →
    y (.inr (g,i)) = y (.inr (g,j))

def Returns (μ : ProbabilityMeasure (Signals N B)) (v : Mixed.Family) :=
  ∀ U ∈ v, ∀ F : Finset (Member (masks N) × Member B),
    ∀ᵐ y ∂μ.toMeasure, {m ∈ U | ∀ p ∈ F,
      (a.term p.2).test (a.localSample p.1 p.2 y,m) = y (.inr p)}.Infinite

theorem recurs (r : a.Returns μ v) : (a.circuit h).Recurs μ v := by
  simpa only [Syntax.Recurs,a.evaluates,Returns] using r

theorem arguments (e : ∀ i, C.term i = a.term (s i)) (g : Member (masks N))
    (y : Signals N B) (coh : ∀ i j : Member B, a.term i = a.term j →
      y (.inr (g,i)) = y (.inr (g,j))) (i : ℕ) :
    let z := sample numbers.toEmbedding s ((a.circuit h).observe g y)
    (z.1,C.answers i z) = a.localSample g (s i) y := by
  intro z
  refine Prod.ext rfl (funext fun j => ?_)
  have p := Circuit.child C i j
  rw [e i,a.child] at p
  change ((C.index i j).map z.2).getD false =
    Syntax.lookup g y (readAt (a.wire (s i).val) j)
  unfold Syntax.lookup
  cases b : C.index i j with
  | none =>
    rw [b] at p
    split <;> simp_all only [dite_true,dite_false,Option.map_none,Option.getD_none,
      reduceCtorEq]
  | some u =>
    rw [b] at p
    split
    · rename_i l
      rw [dite_eq_left l,Option.map_some] at p
      exact coh _ _ ((e u).symm.trans (Option.some.inj p.symm))
    · rename_i l
      simp only [dite_eq_right l,Option.map_some,reduceCtorEq] at p

theorem interprets (e : ∀ i, C.term i = a.term (s i)) (coh : a.Coherent μ) :
    Interprets (μ.map ((a.circuit h).observe (origin h))) numbers.toEmbedding s C.tests := by
  have obs := (a.circuit h).observe_measurable (origin h)
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro m
  have meas : MeasurableSet {y : Sheet B |
      C.tests i (sample numbers.toEmbedding s y) m = y (.inr (s i,some m))} :=
    measurableSet_eq_fun ((C.measurable_tests _ _).comp (sample_measurable _ _))
      (measurable_pi_apply _)
  apply (ae_map_iff obs.aemeasurable meas).mpr
  filter_upwards [coh] with y hy
  change C.tests i (sample numbers.toEmbedding s ((a.circuit h).observe (origin h) y)) m =
    (a.circuit h).test (origin h) (s i) m y
  rw [Listing.tests,e i,a.arguments h e _ y (hy _),a.evaluates]

end Indexing

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
