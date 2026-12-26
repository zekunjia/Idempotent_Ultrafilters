module

public import Idempotent_Ultrafilters.RawImage

/-! # Ground codes for forcing values and dense requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

def Coded (f : P → Prop) := ∃ t ∈ M, ∀ p, f p ↔ S.code p ∈ t

def Local (A : Assertion P) :=
  S.Coded A.forces ∧ ∀ D ∈ A.demands, S.Coded (fun p => p ∈ D)

open Assertion

universe v

variable {f g : P → Prop} {ι : Type v} {F : ι → Assertion P} {A B : Assertion P}

theorem coded_of_def (h : TransitiveZF M) {R : V → Prop}
    (hr : Definable M (fun v : Env 1 => R (v 0))) (he : ∀ p, f p ↔ R (S.code p)) :
    S.Coded f := by
  obtain ⟨t,ht,heq⟩ := hr.separate h S.inside
  exact ⟨t,ht,fun p => (he p).trans
    ((and_iff_right (S.point p)).symm.trans (heq _).symm)⟩

theorem coded_iff (hf : S.Coded f) (he : ∀ p, f p ↔ g p) : S.Coded g := by
  obtain ⟨t,ht,heq⟩ := hf
  exact ⟨t,ht,fun p => (he p).symm.trans (heq p)⟩

theorem coded_or (h : TransitiveZF M) (hf : S.Coded f) (hg : S.Coded g) :
    S.Coded (fun p => f p ∨ g p) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  have hu := h.unions _ (h.pairing _ ha _ hb)
  rw [ZFSet.sUnion_pair] at hu
  exact ⟨_,hu,fun p => (or_congr (he p) (he' p)).trans ZFSet.mem_union.symm⟩

/-- The condition has no strengthening with the indicated property. -/
theorem coded_avoid (h : TransitiveZF M) (hf : S.Coded f) :
    S.Coded (fun p => ∀ q ≤ p, ¬f q) := by
  obtain ⟨t,ht,he⟩ := hf
  let R (x : V) := ∀ y ∈ S.carrier, S.refines y x → y ∉ t
  have hr : Definable M (fun v : Env 1 => R (v 0)) := by
    unfold R
    apply Tower.ball h (Term.param S.inside)
    exact (S.test (first M 1) (first M 0).weaken).imp
      ((first M 1).mem (Term.param ht)).neg
  apply S.coded_of_def h (R := R) hr
  intro p
  constructor
  · intro hn y hy hyx
    obtain ⟨q,rfl⟩ := (S.elements y).mp hy
    exact fun hq => hn q ((S.law q p).mp hyx) ((he q).mpr hq)
  · exact fun hn q hq hfq => hn _ (S.point q) ((S.law q p).mpr hq) ((he q).mp hfq)

theorem local_gate (h : TransitiveZF M) (a : P) : S.Local (gate a) := by
  have hc : S.Coded (fun p => p ≤ a) :=
    S.coded_of_def h (R := fun x => S.refines x (S.code a))
      (S.test (first M 0) (Term.param (S.internal h a))) fun p => (S.law p a).symm
  have hn := S.coded_avoid h hc
  constructor
  · apply S.coded_iff (S.coded_avoid h hn)
    intro p
    rw [forces_gate]
    simp
  · rintro D rfl
    apply S.coded_iff (S.coded_or h hc hn)
    intro p
    simp

/-- For an arbitrarily indexed family, it is the union of the positive
values that must be coded. No internal enumeration of the index type
is needed. -/
theorem local_noneOf (h : TransitiveZF M) (hf : ∀ i, S.Local (F i))
    (hc : S.Coded fun p => ∃ i, (F i).forces p) : S.Local (noneOf F) := by
  have hforce : S.Coded (noneOf F).forces := by
    apply S.coded_iff (S.coded_avoid h hc)
    intro p
    simp [noneOf]
  refine ⟨hforce,?_⟩
  rintro D (rfl|hd)
  · exact S.coded_or h hforce hc
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
  exact (hf i).2 _ hi

theorem local_neg (h : TransitiveZF M) (ha : S.Local A) : S.Local A.neg := by
  apply S.local_noneOf h (F := fun _ : Unit => A) (fun _ => ha)
  exact S.coded_iff ha.1 fun _ => ⟨fun e => ⟨(),e⟩,fun ⟨_,e⟩ => e⟩

theorem local_any (h : TransitiveZF M) (hf : ∀ i, S.Local (F i))
    (hc : S.Coded fun p => ∃ i, (F i).forces p) : S.Local (Assertion.any F) :=
  S.local_neg h (S.local_noneOf h hf hc)

theorem local_all (h : TransitiveZF M) (hf : ∀ i, S.Local (F i))
    (hc : S.Coded fun p => ∃ i, (F i).neg.forces p) : S.Local (Assertion.all F) :=
  S.local_noneOf h (fun i => S.local_neg h (hf i)) hc

theorem local_both (h : TransitiveZF M) (ha : S.Local A) (hb : S.Local B) :
    S.Local (A.both B) := by
  apply S.local_all h (F := fun b : Bool => if b then A else B)
  · intro b
    cases b <;> assumption
  apply S.coded_iff (S.coded_or h (S.local_neg h hb).1 (S.local_neg h ha).1)
  intro p
  simp [Bool.exists_bool]

theorem local_imp (h : TransitiveZF M) (ha : S.Local A) (hb : S.Local B) :
    S.Local (A.imp B) :=
  S.local_neg h (S.local_both h ha (S.local_neg h hb))

end Idempotent_Ultrafilters.Universe.Site
