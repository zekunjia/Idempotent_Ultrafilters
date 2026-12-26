module

public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Order.Ideal
public import Mathlib.Data.Set.Countable

/-! # Dense requirements and forcing assertions

Smaller conditions are stronger. A forcing assertion carries a family of
dense sets sufficient for its interpretation. This separates the truth
lemma from the existence of a filter meeting the indicated requirements.
No filter is assumed to meet every dense set in the ambient universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u v

variable {P : Type u} [Preorder P]

structure IsFilter (G : Set P) : Prop where
  inhabited : G.Nonempty
  upward : ∀ {p q : P}, p ∈ G → p ≤ q → q ∈ G
  common : ∀ {p q : P}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q

def Dense (D : Set P) := ∀ p : P, ∃ q ∈ D, q ≤ p

def Meets (G : Set P) (R : Set (Set P)) := ∀ D ∈ R, ∃ p ∈ G, p ∈ D

/-- Rasiowa–Sikorski in the convention that lower conditions are stronger. -/
theorem exists_filter (p : P) {R : Set (Set P)} (hc : R.Countable)
    (hd : ∀ D ∈ R, Dense D) : ∃ G : Set P, IsFilter G ∧ p ∈ G ∧ Meets G R := by
  let _ : Encodable R := hc.toEncodable
  let C (d : R) : Order.Cofinal Pᵒᵈ :=
    ⟨{x | OrderDual.ofDual x ∈ d.val}, fun x => hd _ d.property x⟩
  let I := Order.idealOfCofinals (OrderDual.toDual p) C
  let G := {x : P | OrderDual.toDual x ∈ I}
  have hp : p ∈ G := Order.mem_idealOfCofinals (OrderDual.toDual p) C
  refine ⟨G,⟨⟨p,hp⟩,fun h e => I.lower e h,?_⟩,hp,?_⟩
  · intro a b ha hb
    obtain ⟨r,hr,hra,hrb⟩ := I.directed _ ha _ hb
    exact ⟨OrderDual.ofDual r,hr,hra,hrb⟩
  · intro D hD
    obtain ⟨r,hr,hi⟩ :=
      Order.cofinal_meets_idealOfCofinals (OrderDual.toDual p) C ⟨D,hD⟩
    exact ⟨OrderDual.ofDual r,hi,hr⟩

/-- A regular forcing value and its interpretation on filters. -/
structure Assertion (P : Type u) [Preorder P] where
  holds : Set P → Prop
  forces : P → Prop
  demands : Set (Set P)
  dense : ∀ D ∈ demands, Dense D
  stronger : ∀ {p q : P}, q ≤ p → forces p → forces q
  regular : ∀ p, (∀ q ≤ p, ∃ r ≤ q, forces r) → forces p
  truth : ∀ G, IsFilter G → Meets G demands → (holds G ↔ ∃ p ∈ G, forces p)

namespace Assertion

def Small (A : Assertion P) : Prop := A.demands.Countable

/-- The assertion that a given condition belongs to the filter. -/
def gate (a : P) : Assertion P where
  holds G := a ∈ G
  forces p := ∀ q ≤ p, ∃ r ≤ q, r ≤ a
  demands := {{p | p ≤ a ∨ ¬∃ q ≤ p, q ≤ a}}
  dense := by
    rintro D rfl p
    by_cases h : ∃ q ≤ p, q ≤ a
    · obtain ⟨q,hq,ha⟩ := h
      exact ⟨q,Or.inl ha,hq⟩
    exact ⟨p,Or.inr h,le_rfl⟩
  stronger := fun e h r hr => h r (hr.trans e)
  regular := by
    intro p h q he
    obtain ⟨r,hr,hf⟩ := h q he
    obtain ⟨s,hs,ha⟩ := hf r le_rfl
    exact ⟨s,hs.trans hr,ha⟩
  truth := by
    intro G hg hm
    constructor
    · exact fun ha => ⟨a,ha,fun q hq => ⟨q,le_rfl,hq⟩⟩
    · rintro ⟨p,hp,hf⟩
      obtain ⟨q,hq,he|hn⟩ := hm _ (mem_singleton _)
      · exact hg.upward hq he
      obtain ⟨r,_,hrp,hrq⟩ := hg.common hp hq
      obtain ⟨s,hs,hsa⟩ := hf r hrp
      exact (hn ⟨s,hs.trans hrq,hsa⟩).elim

variable {ι : Type v}

/-- Simultaneous negation: no member of the family holds. Its decision
set requires either forcing this negation or exhibiting a forced member. -/
def noneOf (A : ι → Assertion P) : Assertion P where
  holds G := ∀ i, ¬(A i).holds G
  forces p := ∀ q ≤ p, ∀ i, ¬(A i).forces q
  demands := insert {p | (∀ q ≤ p, ∀ i, ¬(A i).forces q) ∨ ∃ i, (A i).forces p}
    (⋃ i, (A i).demands)
  dense := by
    rintro D (rfl|hd)
    · intro p
      by_cases h : ∀ q ≤ p, ∀ i, ¬(A i).forces q
      · exact ⟨p,Or.inl h,le_rfl⟩
      push Not at h
      obtain ⟨q,hq,i,hi⟩ := h
      exact ⟨q,Or.inr ⟨i,hi⟩,hq⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hd
      exact (A i).dense D hi
  stronger := fun e h r hr => h r (hr.trans e)
  regular := by
    intro p h q hq i hi
    obtain ⟨r,hr,hn⟩ := h q hq
    exact hn r le_rfl i ((A i).stronger hr hi)
  truth := by
    intro G hg hm
    have h (i) := (A i).truth G hg
      (fun D hD => hm D (Or.inr (mem_iUnion.mpr ⟨i,hD⟩)))
    constructor
    · intro hn
      obtain ⟨p,hp,hp'|⟨i,hi⟩⟩ := hm _ (mem_insert _ _)
      · exact ⟨p,hp,hp'⟩
      exact (hn i ((h i).mpr ⟨p,hp,hi⟩)).elim
    · rintro ⟨p,hp,hf⟩ i hi
      obtain ⟨q,hq,hq'⟩ := (h i).mp hi
      obtain ⟨r,_,hrp,hrq⟩ := hg.common hp hq
      exact hf r hrp i ((A i).stronger hrq hq')

def neg (A : Assertion P) := noneOf fun _ : Unit => A

def any (A : ι → Assertion P) := (noneOf A).neg

def all (A : ι → Assertion P) := noneOf fun i => (A i).neg

def both (A B : Assertion P) := all (fun b : Bool => if b then A else B)

def imp (A B : Assertion P) := (A.both B.neg).neg

variable {G : Set P} {A B : Assertion P} {F : ι → Assertion P}

@[simp] theorem holds_gate {p : P} : (gate p).holds G ↔ p ∈ G := Iff.rfl
@[simp] theorem holds_neg : A.neg.holds G ↔ ¬A.holds G := by simp [neg,noneOf]
@[simp] theorem holds_any : (any F).holds G ↔ ∃ i, (F i).holds G := by
  simp only [any,holds_neg,noneOf,not_forall,not_not]
@[simp] theorem holds_all : (all F).holds G ↔ ∀ i, (F i).holds G := by
  change (∀ i, ¬(F i).neg.holds G) ↔ _
  simp
@[simp] theorem holds_both : (A.both B).holds G ↔ A.holds G ∧ B.holds G := by
  simp [both,Bool.forall_bool,and_comm]
@[simp] theorem holds_imp : (A.imp B).holds G ↔ (A.holds G → B.holds G) := by
  simp [imp]

theorem small_gate (p : P) : (gate p).Small := countable_singleton _
theorem small_noneOf [Countable ι] (h : ∀ i, (F i).Small) : (noneOf F).Small :=
  (countable_iUnion h).insert _
theorem Small.neg (h : A.Small) : A.neg.Small := small_noneOf fun _ => h
theorem small_any [Countable ι] (h : ∀ i, (F i).Small) : (any F).Small :=
  (small_noneOf h).neg
theorem small_all [Countable ι] (h : ∀ i, (F i).Small) : (all F).Small :=
  small_noneOf fun i => (h i).neg
theorem Small.both (ha : A.Small) (hb : B.Small) : (A.both B).Small :=
  small_all fun b => by cases b <;> assumption
theorem Small.imp (ha : A.Small) (hb : B.Small) : (A.imp B).Small :=
  (ha.both hb.neg).neg

/-- For countably many requirements, forcing is equivalent to truth
in every sufficiently generic filter through a condition. -/
theorem Small.forces_iff (ha : A.Small) (p : P) :
    A.forces p ↔ ∀ G, IsFilter G → p ∈ G → Meets G A.demands → A.holds G := by
  constructor
  · exact fun h G hg hp hm => (A.truth G hg hm).mpr ⟨p,hp,h⟩
  · intro h
    apply A.regular
    intro q hq
    obtain ⟨G,hg,hgq,hm⟩ := exists_filter q ha A.dense
    obtain ⟨s,hs,hf⟩ := (A.truth G hg hm).mp (h G hg (hg.upward hgq hq) hm)
    obtain ⟨r,_,hrq,hrs⟩ := hg.common hgq hs
    exact ⟨r,hrq,A.stronger hrs hf⟩

end Assertion
end Idempotent_Ultrafilters.ForcingName
