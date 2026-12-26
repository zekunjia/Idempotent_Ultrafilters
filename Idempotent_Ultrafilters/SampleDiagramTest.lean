module

public import Idempotent_Ultrafilters.SampleDiagram

/-! # Definability and finite dependence of the diagram checks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Diagram

open ForcingName Set

/-- Each relation in the enumeration can be queried inside the model.
The two possible readings are separate tests, not variables of set theory. -/
structure Coded (d : Diagram) (M : Set V) : Prop where
  le : ∀ {l : ℕ} {i j : Env l → ℕ}, Number M i → Number M j →
    Definable M fun v => d.le (i v) (j v)
  compatible : ∀ {l : ℕ} {i j : Env l → ℕ}, Number M i → Number M j →
    Definable M fun v => d.compatible (i v) (j v)
  request : ∀ {l : ℕ} {i j : Env l → ℕ}, Number M i → Number M j →
    Definable M fun v => d.request (i v) (j v)
  mask : ∀ b : Bool, ∀ {l : ℕ} {i j : Env l → ℕ}, Number M i → Number M j →
    Definable M fun v => d.mask b (i v) (j v)
  row : ∀ b : Bool, ∀ {l : ℕ} {i j m : Env l → ℕ}, Number M i → Number M j → Number M m →
    Definable M fun v => d.row b (i v) (j v) (m v)
  sign : ∀ b : Bool, ∀ {l : ℕ} {i : Env l → ℕ}, Number M i →
    Definable M fun v => d.sign b (i v)

variable {M : Set V} {d : Diagram} {l : ℕ} {a r u : Env l → Set ℕ} {i j m : Env l → ℕ}

private theorem Coded.edge (cd : d.Coded M) (hu : RealTerm M u)
    (hi : Number M i) (hj : Number M j) : Definable M fun v => d.Edge (u v) (i v) (j v) :=
  (FilterTest.digit hi hu).imp (((cd.le hi hj).imp (FilterTest.digit hj hu)).and
    ((FilterTest.digit hj hu).imp (cd.compatible hi hj)))

private theorem Coded.reports (cd : d.Coded M) (h : TransitiveZF M) (b : Bool)
    (ha : RealTerm M a) (hr : RealTerm M r) (hu : RealTerm M u)
    (hi : Number M i) (hj : Number M j) (hm : Number M m) :
    Definable M fun v => d.Reports b (a v) (r v) (u v) (i v) (j v) (m v) := by
  have bit := FilterTest.digit hj ha
  have cell := FilterTest.digit (numbered h hj hm) hr
  apply (FilterTest.digit hi hu).imp
  apply (cd.sign (!b) hi).neg.and
  apply ((cd.mask true hi hj).imp bit).and
  apply ((cd.mask false hi hj).imp bit.neg).and
  exact ((cd.row true hi hj hm).imp cell).and ((cd.row false hi hj hm).imp cell.neg)

theorem Coded.local_test (cd : d.Coded M) (h : TransitiveZF M) {k : ℕ → ℕ}
    (hk : MapCode M k) (b : Bool) : Rel.Profile.LocalTest M (fun n => d.Check b n (k n)) := by
  intro l n a r u hn ha hr hu
  have i := (first M l).num h
  unfold Check
  apply Definable.and
  · apply exNat h
    exact ((i.mem (apply_number h hk hn).lift).congr fun _ _ => nat_mem).and
      ((FilterTest.digit i hu.weaken).and (cd.request hn.lift i))
  apply allNat h
  apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
  apply allNat h
  have j := (first M (l+1)).num h
  apply ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
  apply (cd.edge hu.weaken.weaken i.lift j).and
  apply allNat h
  have m := (first M (l+2)).num h
  apply ((m.mem hn.lift.lift.lift).congr fun _ _ => nat_mem).imp
  exact cd.reports h b ha.weaken.weaken.weaken hr.weaken.weaken.weaken hu.weaken.weaken.weaken
    i.lift.lift j.lift m

theorem finite_test (d : Diagram) (k : ℕ → ℕ) (b : Bool) :
    Rel.Profile.FiniteTest (fun n => d.Check b n (k n)) := by
  intro n
  obtain ⟨t,ht⟩ := (((finite_Iio n).prod (finite_Iio n)).image
    (fun p => Bases.cell p.1 p.2)).bddAbove
  refine ⟨k n + n + t + 1,?_⟩
  intro A R U B S W eq
  unfold Check
  apply and_congr
  · exact exists_congr fun i => and_congr_right fun hi =>
      and_congr (eq i (by omega)).2.2 Iff.rfl
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  have ei := (eq i (by omega)).2.2
  have ej := eq j (by omega)
  apply and_congr
  · simp only [Edge,ei,ej.2.2]
  apply forall_congr'
  intro m
  apply imp_congr_right
  intro hm
  have bound : Bases.cell j m ≤ t := ht ⟨(j,m),⟨hj,hm⟩,rfl⟩
  simp only [Reports,ei,ej.1,(eq (Bases.cell j m) (by omega)).2.1]

end Idempotent_Ultrafilters.Universe.Sample.Diagram
