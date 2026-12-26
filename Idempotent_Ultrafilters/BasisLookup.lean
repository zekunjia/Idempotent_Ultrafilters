module

public import Idempotent_Ultrafilters.BasisRelative
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-! # Internal lookup tables for initial-segment computations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisOrder

open ForcingName Bases
open scoped Classical

variable {M : Set V} {R : OrderRel} {A d t : Set ℕ}

/-- Initial segments including the last element can be enumerated by a
single internal real, with repetitions allowed. -/
structure Scheme (M : Set V) (R : OrderRel) : Prop where
  restricted : Restricted M R
  plain : Mixed.PlainOrderOn (reals M) R
  wf : WellFounded R
  trans : ∀ ⦃A B C⦄, R A B → R B C → R A C
  tri : ∀ ⦃A B⦄, A ∈ reals M → B ∈ reals M → R A B ∨ A = B ∨ R B A
  segment : ∀ A ∈ reals M, ∃ d ∈ reals M, ∀ X, (R X A ∨ X = A) ↔ ∃ i, row d i = X

/-- This expression makes sense before totality or uniqueness of the
records has been proved. It is the union of all reported answers. -/
def lookup (M : Set V) (R : OrderRel) (X : Set ℕ) :=
  {n | ∃ S ∈ reals M, Reports M R X S ∧ n ∈ S}

theorem pair_relation {P : OrderRel} (h : TransitiveZF M)
    (d : Mixed.PlainRelationOn (reals M) (fun v : Mixed.Tuple 0 2 => P (v.2 0) (v.2 1)))
    {k : ℕ} {x y : Env k → Set ℕ} (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M (fun v => P (x v) (y v)) := by
  obtain ⟨φ,_,e⟩ := d
  let b (v : Env k) := Mixed.push (x v) (Mixed.push (y v) Fin.elim0)
  have slots : ∀ i, RealTerm M (fun v => b v i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => exact Fin.elim0 i
  have empty : family ∅ ∈ M := by
    rw [show family ∅ = ∅ from ZFSet.ext fun _ => by simp [mem_family_iff]]
    exact h.empty
  apply (translate h empty (a := fun _ => Fin.elim0) (b := b)
    (fun i => Fin.elim0 i) slots φ).congr
  intro v hv
  exact (e (Fin.elim0,b v) fun i => (slots i).closed v hv).symm

theorem reports_def (h : TransitiveZF M) (r : Scheme M R)
    {k : ℕ} {x y : Env k → Set ℕ} (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M (fun v => Reports M R (x v) (y v)) :=
  pair_relation (P := Reports M R) h (reports_on h r.restricted r.plain 0 1) hx hy

theorem lookup_term (h : TransitiveZF M) (r : Scheme M R)
    {k : ℕ} {x : Env k → Set ℕ} (hx : RealTerm M x) :
    RealTerm M (fun v => lookup M R (x v)) := by
  apply realAbstraction h (fun v n => ∃ S ∈ reals M, Reports M R (x v) S ∧ n ∈ S)
  apply exReal h
  have y := (first M (k+1)).toReal h
  exact (reports_def h r hx.weaken.weaken y).and (FilterTest.digit ((first M k).num h).lift y)

noncomputable def update (M : Set V) (R : OrderRel) (A S X : Set ℕ) :=
  if X = A then S else lookup M R X

theorem update_mem (h : TransitiveZF M) (r : Scheme M R) (ma : A ∈ reals M)
    (md : d ∈ reals M) {S : Set ℕ} (ms : S ∈ reals M) :
    pack (fun i => update M R A S (row d i)) ∈ reals M := by
  apply array_pack h
  apply omegaGraph_of_term h
  have x := array_row h md ((first M 0).num h)
  have eq := (x.weaken.eq (Term.param (mem_reals.mp ma))).congr
    (Q := fun v => row d (num (drop v 0)) = A) fun _ _ => real_inj.eq_iff
  apply realAbstraction h (fun v n => n ∈ update M R A S (row d (num (v 0))))
  have n := (first M 1).num h
  have ys : RealTerm M (fun _ : Env 2 => S) := Term.param ms
  have z := lookup_term h r x
  apply ((eq.and (FilterTest.digit n ys)).or
    (eq.neg.and (FilterTest.digit n z.weaken))).congr
  intro v _
  by_cases e : row d (num (drop v 0)) = A <;> simp [e,update]

/-- Each member of the output family has a positive final row. -/
def accepts (M : Set V) (R : OrderRel) : Mixed.Family :=
  {A ∈ reals M | ∃ S ∈ reals M, Reports M R A S ∧ Positive S A}

theorem accepts_plain (h : TransitiveZF M) (r : Scheme M R) :
    Mixed.ParameterFreeOn (reals M) (accepts M R) := by
  have d : Mixed.PlainRelationOn (reals M) fun v : Mixed.Tuple 0 1 =>
      ∃ S ∈ reals M, Reports M R (v.2 0) S ∧ Positive S (v.2 0) := by
    apply Mixed.PlainRelationOn.exSet
    exact (reports_on h r.restricted r.plain 1 0).conj (positive_on 0 1)
  obtain ⟨φ,p,e⟩ := d
  refine ⟨φ,p,Set.ext fun A => and_congr_right fun ma => ?_⟩
  exact e (Fin.elim0,Mixed.push A Fin.elim0) (Mixed.push_mem ma fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.BasisOrder
