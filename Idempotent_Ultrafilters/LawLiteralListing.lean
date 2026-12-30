module

public import Idempotent_Ultrafilters.LawLiteralPosition

/-! # An enumeration retaining every original slot, including repetitions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Position

variable {f : ℕ → Position N} {C : Listing}

structure Lists (f : ℕ → Position N) (C : Listing) : Prop where
  eq : ∀ i, C.term i = (f i).term
  next : ∀ i n, (C.index i n).map f = (f i).child n

theorem listing {idx : ℕ → ℕ → Option ℕ}
    (next : ∀ i n, (idx i n).map f = (f i).child n) :
    ∃ C, Lists f C ∧ C.index = idx := by
  let t := fun i => (f i).term
  have ch (i n) : (t i).child n = (idx i n).map t := by
    rw [show t i = (f i).term from rfl,child_term,← next,Option.map_map]
    rfl
  have cl (i j : ℕ) (u : Law.Term) (eq : (t i).child j = some u) : ∃ b, t b = u := by
    rw [ch] at eq
    cases a : idx i j with
    | none => rw [a] at eq; contradiction
    | some b => rw [a] at eq; exact ⟨b,Option.some.inj eq⟩
  obtain ⟨L,hL⟩ := Listing.of_closed cl
  have exactIdx (i j) : L.base.index (L.slot i) j = (idx i j).map L.slot := by
    have a := L.base.child (L.slot i) j
    change (L.term i).child j = _ at a
    rw [hL,ch] at a
    cases c : L.base.index (L.slot i) j <;> cases b : idx i j <;>
      simp only [c,b,Option.map_some,Option.map_none] at a ⊢
    · contradiction
    · contradiction
    apply congrArg some
    apply L.base.inj
    rw [← Option.some.inj a,← hL]
    rfl
  exact ⟨⟨L.base,L.slot,idx,exactIdx⟩,⟨congrFun hL,next⟩,rfl⟩

noncomputable def label (d : System N W v R) (e : Position N) :=
  e.program.gateLabel d e.gate

theorem Lists.answers (a : Lists f C) (i : ℕ) (z : Law.Sample) (β : ℕ → Bool)
    (h : ∀ j, (f j).program = (f i).program → z.2 j = β (f j).gate) :
    C.answers i z = (f i).args β := by
  funext n
  have b := a.next i n
  rw [Listing.answers,args,← b]
  cases c : C.index i n with
  | none => rfl
  | some j =>
    rw [c,Option.map_some] at b
    exact h j ((f i).child_program b.symm)

end Circuit.Position

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
