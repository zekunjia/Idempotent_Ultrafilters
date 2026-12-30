module

public import Idempotent_Ultrafilters.LawReindexGates

/-! # Decoding the tests and children of a well-founded program

A query at a strict descendant uses the corresponding child answer.
The other gates are interpreted as a Borel test on the mask and that
sequence of answers. All gates retain their original numerical slots.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (P : Program N) (d : System N W v R)

set_option synthInstance.maxSize 512

noncomputable def truth (z : Law.Sample) (i : ℕ)
    (prev : ∀ j, edge P.raw j i → Prop) : Prop :=
  if opcode P.raw i = 0 then False
  else if opcode P.raw i = 1 then z.1 (numbers.symm (port P.raw i 0)) = true
  else if h : opcode P.raw i = 2 then ¬∃ k, prev (port P.raw i k) ⟨h.ge,k,rfl⟩
  else z.2 i = true

noncomputable def reads (z : Law.Sample) : ℕ → Prop :=
  P.founded.fix (C := fun _ => Prop) (P.truth z)

theorem reads_eq (z : Law.Sample) (i : ℕ) : P.reads z i =
    if opcode P.raw i = 0 then False
    else if opcode P.raw i = 1 then z.1 (numbers.symm (port P.raw i 0)) = true
    else if opcode P.raw i = 2 then ¬∃ k, P.reads z (port P.raw i k)
    else z.2 i = true := by
  conv => lhs; rw [reads,WellFounded.fix_eq,truth]
  by_cases h : opcode P.raw i = 2 <;> simp [reads,h]

theorem measurable_reads (i : ℕ) : MeasurableSet {z | P.reads z i} := by
  induction i using P.founded.induction with
  | h i ih =>
    simp only [reads_eq P _ i]
    split
    · simp
    split
    · have m : Measurable fun z : Law.Sample => z.1 (numbers.symm (port P.raw i 0)) :=
        (measurable_pi_apply _).comp measurable_fst
      exact m (measurableSet_singleton true)
    split
    · rename_i e
      change MeasurableSet {z | ∃ k, P.reads z (port P.raw i k)}ᶜ
      rw [ofPred_exists]
      exact (MeasurableSet.iUnion fun k => ih _ ⟨e.ge,k,rfl⟩).compl
    have m : Measurable fun z : Law.Sample => z.2 i := (measurable_pi_apply _).comp measurable_snd
    exact m (measurableSet_singleton true)

noncomputable def test (i : ℕ) (z : Law.Sample × ℕ) : Bool :=
  Decidable.decide (P.reads z.1 (port P.raw i z.2))

theorem measurable_test (i : ℕ) : Measurable (P.test i) := by
  apply measurable_to_bool
  change MeasurableSet {z | P.test i z = true}
  simp only [test,decide_eq_true_eq]
  have eq : {z : Law.Sample × ℕ | P.reads z.1 (port P.raw i z.2)} =
      ⋃ m, Prod.snd ⁻¹' {m} ∩ Prod.fst ⁻¹' {z | P.reads z (port P.raw i m)} := by
    ext z
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun m =>
    (measurable_snd (measurableSet_singleton m)).inter (measurable_fst (P.measurable_reads _))

def below (i j : ℕ) := Relation.TransGen (edge P.raw) j i ∧ 3 ≤ opcode P.raw j

noncomputable def make (i : ℕ)
    (prev : ∀ j, Relation.TransGen (edge P.raw) j i → Law.Term) : Law.Term :=
  .node (P.test i) (P.measurable_test i) (fun j =>
    if a : P.below i j then some (prev j a.1) else none)

noncomputable def tree : ℕ → Law.Term :=
  P.founded.transGen.fix (C := fun _ => Law.Term) P.make

theorem tree_test (i : ℕ) : (P.tree i).test = P.test i := by
  rw [tree,WellFounded.fix_eq]
  rfl

theorem tree_child (i j : ℕ) : (P.tree i).child j =
    if P.below i j then some (P.tree j) else none := by
  conv => lhs; rw [tree,WellFounded.fix_eq,make,Law.Term.child]
  by_cases b : P.below i j <;> simp [tree,b]

theorem reads_display (i : ℕ) (z : Law.Sample) (y : Sheet d.B)
    (mask : ∀ n, z.1 (numbers.symm n) = y (.inl n))
    (ans : ∀ j, P.below i j → z.2 j = y (.inr (P.gateLabel d j,none)))
    (k : ℕ) (hk : Relation.TransGen (edge P.raw) k i) :
    P.reads z k ↔ y ∈ P.display d k := by
  induction k using P.founded.induction with
  | h k ih =>
    rw [reads_eq,display_eq]
    by_cases a : opcode P.raw k = 0
    · simp [a]
    by_cases b : opcode P.raw k = 1
    · simp only [ite_eq_right a,ite_eq_left b,mem_ofPred_eq,mask]
    by_cases c : opcode P.raw k = 2
    · simp only [c,OfNat.ofNat_ne_zero,ite_false,show (2 : ℕ) ≠ 1 by decide,ite_true,
        mem_compl_iff,mem_iUnion]
      exact not_congr (exists_congr fun j => ih _ ⟨c.ge,j,rfl⟩
        ((Relation.TransGen.single (r := edge P.raw) ⟨c.ge,j,rfl⟩).trans hk))
    simp only [ite_eq_right a,ite_eq_right b,ite_eq_right c,mem_ofPred_eq,ans k ⟨hk,by omega⟩]

theorem tree_equation {i : ℕ} (hi : 3 ≤ opcode P.raw i) (m : ℕ) :
    ∀ᵐ y ∂d.law.toMeasure, ∀ z : Law.Sample,
      (∀ n, z.1 (numbers.symm n) = y (.inl n)) →
      (∀ j, P.below i j → z.2 j = y (.inr (P.gateLabel d j,none))) →
        (P.tree i).test (z,m) = y (.inr (P.gateLabel d i,some m)) := by
  have q := (System.Visible.row d (P.gateLabel d i) m).meaning
  have r := ((P.result d).label P.inside (P.values_mem d) P.founded i).2 m
  change row N (coords N d.H) (P.gateLabel d i).val m = _ at r
  rw [r] at q
  filter_upwards [(P.displays d _).unique q] with y hy
  intro z mask ans
  rw [P.tree_test,test,Bool.eq_iff_iff,decide_eq_true_eq]
  exact (P.reads_display d i z y mask ans _
    (.single ⟨le_trans (by decide : 2 ≤ 3) hi,m,rfl⟩)).trans hy

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
