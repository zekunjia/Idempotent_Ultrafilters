module

public import Idempotent_Ultrafilters.MassObserveChildren
public import Idempotent_Ultrafilters.MassObserveLimit

/-! # Measurable tests on the lower-ranked answer slots -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

theorem reads_digit (hv : Set.univ ∈ v) (i m : ℕ) :
    ∃ U : Set Sample, MeasurableSet U ∧
      d.Meaning (row N (coords N d.H) (l.pos i).val m) (l.feed c i ⁻¹' U) := by
  rw [pos,d.relocate_eq]
  apply from_limit (d.moved_event _ _ _)
  intro n
  obtain ⟨F,sf,ff,e⟩ := d.moved_support (l.entry i).1 (l.entry i).2 m n
  exact from_pattern ((d.moved_event _ _ _).2.2.1 n) ff e
    (fun j => l.read_lower c hv i (sf j.property))

theorem reads_test (hv : Set.univ ∈ v) :
    ∃ t : ℕ → Sample × ℕ → Bool, (∀ i, Measurable (t i)) ∧
      (∀ i j, t i = t j → i = j) ∧
      ∀ᵐ y ∂d.law.toMeasure, ∀ i m,
        t i (l.feed c i y,m) = y (.inr (l.pos i,some m)) := by
  choose U h e using l.reads_digit c hv
  let t (i : ℕ) (z : Sample × ℕ) : Bool := if z.1.2 0
    then Decidable.decide (z.2 = i) else Decidable.decide (z.1 ∈ U i z.2)
  refine ⟨t,?_,?_,?_⟩
  · intro i
    apply measurable_to_bool
    have ma : Measurable fun z : Sample × ℕ => z.1.2 0 :=
      (measurable_pi_apply 0).comp measurable_fst.snd
    have a : MeasurableSet {z : Sample × ℕ | z.1.2 0 = true} :=
      ma (measurableSet_singleton true)
    have p : MeasurableSet {z : Sample × ℕ | z.1 ∈ U i z.2} := by
      have eq : {z : Sample × ℕ | z.1 ∈ U i z.2} =
          ⋃ m : ℕ, (Prod.snd ⁻¹' {m}) ∩ (Prod.fst ⁻¹' U i m) := by ext z; simp
      rw [eq]
      exact MeasurableSet.iUnion fun m =>
        (measurable_snd (measurableSet_singleton m)).inter (measurable_fst (h i m))
    convert (a.inter (measurable_snd (measurableSet_singleton i))).union (a.compl.inter p)
      using 1
    ext z
    cases hz : z.1.2 0 <;> simp [t,hz]
  · intro i j hij
    have z := congrFun hij ((fun _ => false,fun _ => true),i)
    simpa [t] using z.symm
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ?_
    filter_upwards [(e i m).unique (Visible.row d (l.pos i) m).meaning] with y hy
    rw [Bool.eq_iff_iff]
    have off : (l.feed c i y).2 0 = false := rfl
    simp only [t,off,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    exact hy

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
