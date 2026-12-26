module

public import Idempotent_Ultrafilters.LambdaMeeting
public import Idempotent_Ultrafilters.LambdaComplement

/-!
# Two paths through the same internal requirements

At every step we meet a requirement and its pullback under the flip
after a fixed prefix. The resulting path and its flipped image therefore
have the same initial segment and opposite ultrafilter decisions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open scoped Classical

variable {C : Frame indexed} {u : C.Functional}

theorem empty_along (C : Frame indexed) (X : C.Real) : C.Along C.zero X := by
  intro i hi
  have e : C.len C.zero = C.zero := by
    cases indexed with
    | false => exact (C.localRules rfl).emptyLength C.zero C.zero C.zero C.zero
    | true => exact C.unary_numeral Word.length_pr 0
  rw [e] at hi
  exact (hi (C.zero_le i)).elim

/-- An internal path with the opposite tail. -/
theorem flip_path (C : Frame indexed) (k : C.Num) (X : C.Real) :
    ∃ Y : C.Real, ∀ i, C.read Y i = if C.LT i k then C.read X i else
      C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) (C.read X i) := by
  let bar := Primrec.nat_sub.comp (Primrec.const 1) Primrec.id
  let f (i : C.Num) := C.binary Search.pickPrim
    (C.pair (C.unary bar (C.read X i)) (C.read X i)) (C.binary Primrec.nat_sub k i)
  have px : Poly C [N] (fun e => C.read X e.2) := Poly.read X Poly.last
  have d : Poly C [N] (fun e => f e.2) :=
    ((px.unary bar).pair px).binary Search.pickPrim ((Poly.const k).binary Primrec.nat_sub Poly.last)
  obtain ⟨Y, val⟩ := Poly.to_function (f := f) d
  refine ⟨Y, fun i => ?_⟩
  rw [val]
  cases indexed with
  | false =>
    have d := C.localRules rfl
    split
    · exact d.pickRight (C.unary bar (C.read X i)) (C.read X i)
        (C.binary Primrec.nat_sub k i) C.zero ‹_›
    · exact d.pickLeft (C.unary bar (C.read X i)) (C.read X i)
        (C.binary Primrec.nat_sub k i) C.zero (not_not.mp ‹_›)
  | true =>
    have a := Computes.var C (args3 k i (C.read X i)) 0
    have b := Computes.var C (args3 k i (C.read X i)) 1
    have x := Computes.var C (args3 k i (C.read X i)) 2
    have y := ((x.unary bar).binary x Primrec₂.natPair).binary
      (a.binary b Primrec.nat_sub) Search.pickPrim
    split
    · next hi =>
        exact ((b.lt a).imp (y.eq x)).valid (fun z e => by
          simp only [Search.pickValue, Nat.unpair_pair, ite_eq_right (Nat.sub_ne_zero_of_lt e)]) hi
    · next hi =>
        exact ((b.lt a).neg.imp (y.eq (x.unary bar))).valid (fun z e => by
          simp only [Search.pickValue, Nat.unpair_pair, Nat.sub_eq_zero_of_le (not_lt.mp e),
            ite_true]) hi

private theorem joint {D : C.Num → C.Num → Prop} (d : Binary C D)
    (up : ∀ i, C.Up (D i)) (den : ∀ i, C.Dense (D i)) (k : C.Num) :
    let J := fun i p => D i p ∧ D i (C.flip k p)
    Binary C J ∧ (∀ i, C.Up (J i)) ∧ ∀ i, C.Dense (J i) := by
  refine ⟨Numeric.and d (d.on Poly.last.wk ((Poly.const k).flip Poly.last)), ?_, ?_⟩
  · exact fun i => (up i).inter (fun _ _ h => up i (h.flip k))
  · intro i
    refine (den i).inter ?_ (up i)
    intro p
    obtain ⟨q, hq, h⟩ := den i (C.flip k p)
    have a := hq.flip k
    rw [flip_twice] at a
    exact ⟨C.flip k q, a, by simpa only [flip_twice] using h⟩

theorem twins (hu : C.Free u) (a : C.Num) {D : C.Num → C.Num → Prop} (d : Binary C D)
    (up : ∀ i, C.Up (D i)) (den : ∀ i, C.Dense (D i)) :
    ∃ X Y : C.Real, C.Bits X ∧ C.Bits Y ∧ C.Along a X ∧ C.Along a Y ∧
      (∀ i, C.Hits X (D i)) ∧ (∀ i, C.Hits Y (D i)) ∧
      (C.answer u X = C.zero ↔ C.answer u Y ≠ C.zero) := by
  obtain ⟨t, v, e⟩ := joint d up den (C.len a)
  obtain ⟨X, bits, along, hits⟩ := meet hu.toProjects a t v e
  obtain ⟨Y, val⟩ := C.flip_path (C.len a) X
  refine ⟨X, Y, bits, ?_, along, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [val]
    split
    · exact bits i
    exact C.bar_bound _
  · intro i hi
    rw [val, ite_eq_left hi, along i hi]
  · intro i
    obtain ⟨p, hp, b, _⟩ := hits i
    exact ⟨p, hp, b⟩
  · intro i
    obtain ⟨p, hp, _, b⟩ := hits i
    refine ⟨C.flip (C.len a) p, ?_, b⟩
    intro j hj
    rw [flip_length] at hj
    rw [val, flip_bit _ _ _ _ hj, hp j hj]
  · apply hu.opposite X Y (C.len a)
    intro i hi
    have n : ¬ C.LT i (C.len a) := fun e => hi (LT.le e)
    rw [val, ite_eq_right n, ne_eq, bar_zero, not_ne_iff]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
