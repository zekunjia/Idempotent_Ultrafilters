module

public import Idempotent_Ultrafilters.LawGroundApproxIndex

/-! # Internal dictionaries of seed bits, own answer, and immediate answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


variable (d : System N W v R)

noncomputable def markAt (p : V) (j : ℕ) := num (readAt (rightPart p) j)

noncomputable def track (p : V) (j : ℕ) :=
  if markAt p j = 0 then ∅
  else bit N (coords N d.H) (ZFSet.pair ∅ (lookup d (leftPart p) (markAt p j - 1)))

noncomputable def dictionary (p : V) := omegaGraph fun i =>
  if i = i/2 + i/2 then bit N (coords N d.H) (nat (i/2))
  else track d p (i/2)

variable {k} {p : Env k → V} {j : Env k → ℕ}

theorem mark_term (h : TransitiveZF N) (hp : Term N p) (hj : Number N j) :
    Number N fun u => markAt (p u) (j u) :=
  ((hp.rightPart h).readAt hj h).num h

theorem track_term (hp : Term N p) (hj : Number N j) :
    Term N fun u => track d (p u) (j u) := by
  have h := d.model
  have n := mark_term h hp hj
  exact switch_term h n 0 (Term.param h.empty)
    (bit_term h (Term.param (coords_mem h d.universe_mem))
      ((Term.param h.empty).pair (lookup_term d (hp.leftPart h) (Layout.back_term h n)) h))

theorem dictionary_term (hp : Term N p) : Term N fun u => dictionary d (p u) := by
  have h := d.model
  apply Term.graph_by h
  have i := (first N k).num h
  have a := Layout.half_term h i
  have e := (i.eq (plus h a a)).congr fun _ _ => nat_inj.eq_iff
  have x := bit_term h (Term.param (coords_mem h d.universe_mem)) a
  have y := track_term d hp.weaken a
  apply Term.of_graph
  · intro u hu
    split
    · exact x.closed u hu
    · exact y.closed u hu
  have z := first N (k+1)
  have w := e.reindex (Fin.succ : Fin (k+1) → Fin (k+2))
  apply ((w.and (z.eq x.weaken)).or (w.neg.and (z.eq y.weaken))).congr
  intro u _
  simp only [drop,Function.comp_apply]
  split <;> tauto

theorem even (p : V) (j : ℕ) :
    readAt (dictionary d p) (j+j) = bit N (coords N d.H) (nat j) := by
  rw [dictionary,readAt_graph,show (j+j)/2 = j by omega,ite_eq_left rfl]

theorem odd (p : V) (j : ℕ) :
    readAt (dictionary d p) (j+j+1) = track d p j := by
  rw [dictionary,readAt_graph,show (j+j+1)/2 = j by omega,ite_eq_right (by omega)]

theorem slot_root (q : Position N) :
    track d (address q) 0 =
      bit N (coords N d.H) (ZFSet.pair ∅ (Position.label d q).val) := by
  simp [track,markAt,address,slots,at_gate]

theorem slot_child (q : Position N) (n : ℕ) :
    track d (address q) (n+1) =
      ((q.child n).map fun b => bit N (coords N d.H)
        (ZFSet.pair ∅ (Position.label d b).val)).getD ∅ := by
  cases h : q.child n with
  | none => simp [track,markAt,address,slots,h,Position.mark]
  | some b =>
    have e : lookup d q.program.raw b.gate = (Position.label d b).val := by
      rw [← q.child_program h]
      exact at_gate b d
    simp [track,markAt,address,slots,h,Position.mark,e]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
