module

public import Idempotent_Ultrafilters.MassBoundCoded
public import Idempotent_Ultrafilters.MassBoundLaw

/-! # Internal comparison records for finite windows of a board law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set Demand MeasureTheory

variable {N : Set V} {B P : V} {μ : ProbabilityMeasure (Board N B)}
  {Paid : V → ℕ → Prop}

/-- The tests of one demand must all succeed at the same index. -/
def wins (N : Set V) (B a : V) (n : ℕ) : Set (Board N B) :=
  {b | ∃ i ≤ n, start a ≤ i ∧ nat i ∈ base a ∧
    ∀ g : Member (masks N), ∀ t : Member B,
      ZFSet.pair g.val t.val ∈ tests a → agrees t i (side g b)}

/-- Only diagonal comparisons on valid records need to be correct. -/
structure Comparisons (μ : ProbabilityMeasure (Board N B)) (Paid : V → ℕ → Prop) : Prop where
  coded : ∀ {l} {a : Env l → V} {n : Env l → ℕ}, Term N a → Number N n →
    Definable N fun v => Paid (a v) (n v)
  correct : ∀ a, Valid N (masks N) B a → ∀ n, Paid a n ↔
    frac (start a) (start a) < μ.val.real (wins N B a n)

/-- The registry forgets the comparison formula after separation. -/
structure Book (μ : ProbabilityMeasure (Board N B)) (P : V) : Prop where
  inside : P ∈ N
  sound : ∀ b ∈ P, frac (start (leftPart b)) (start (leftPart b)) <
    μ.val.real (wins N B (leftPart b) (num (rightPart b)))
  complete : ∀ g ∈ masks N, ∀ F, FiniteV F → F ⊆ ZFSet.prod (masks N) B →
    ∀ U ∈ masks N, ∀ k n, frac k k < μ.val.real (wins N B (code g F U k) n) →
      ZFSet.pair (code g F U k) (nat n) ∈ P

theorem book_exists (h : TransitiveZF N) (mb : B ∈ N) (d : Comparisons μ Paid) :
    ∃ P, Book μ P := by
  obtain ⟨D,md,vd,all⟩ := registry h mb (masks_mem h)
  obtain ⟨J,mj,j⟩ := cross_mem h md h.infinity
  let P := ZFSet.sep (fun b => Paid (leftPart b) (num (rightPart b))) J
  have mp : P ∈ N :=
    ((Term.param mj).comprehend h (fun _ b => Paid (leftPart b) (num (rightPart b)))
      (d.coded ((first N 0).leftPart h) (((first N 0).rightPart h).num h))).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨P,mp,fun b hb => ?_,?_⟩
  · obtain ⟨bj,p⟩ := ZFSet.mem_sep.mp hb
    refine (d.correct _ ?_ _).mp p
    obtain ⟨a,ma,z,_,rfl⟩ := (j b).mp bj
    rw [leftPart_pair]
    exact vd a ma
  intro g mg F fe sub U mu k n p
  have entry := all g mg F fe sub U mu k
  apply ZFSet.mem_sep.mpr
  refine ⟨(j _).mpr ⟨_,entry,_,nat_mem_omega n,rfl⟩,?_⟩
  rw [leftPart_pair,rightPart_pair,num_nat,d.correct _ (vd _ entry)]
  simpa only [start,Demand.code,rightPart_pair,num_nat] using p

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
