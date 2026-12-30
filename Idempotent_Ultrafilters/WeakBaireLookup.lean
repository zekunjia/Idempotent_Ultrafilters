module

public import Idempotent_Ultrafilters.WeakBaireAddress
public import Idempotent_Ultrafilters.WeakNumbers
public import Idempotent_Ultrafilters.WeakGraphProgram

/-! # Reduction of three-track Baire coding to a unary lookup program

The program must work uniformly on all oracles, all satisfaction
tables for each oracle, and all internal stages of the iteration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal
open Scope (Turn)

variable {C : Frame false} (d : Weak C) [C.SyntaxLaws]

theorem lookup {ι : Type} {A : ι → C.Num → Prop}
    {P : ι → (C.Num → Prop) → C.Num → Prop} (u : Turn C A P)
    (p q : Truth.Expr) (r : PRCode 1) :
    ∃ f : PRCode 1, ∀ (i : ι) (T : C.Real) (Y : C.Num → C.Num → Prop),
      C.Clauses (A i) T → Binary C Y →
      (∀ z, Y C.zero z ↔ C.run (A i) (A i) q z) →
      (∀ j z, Y (C.succ j) z ↔ C.run (A i) (Y j) p z) →
      ∀ z, C.read T (d.M.unary f z) = C.zero ↔ P i (Y (d.M.unary r z)) z := by
  obtain ⟨t,e⟩ := u
  let m := (d.transform t).at1 ((d.numbers p q).at1 r)
  refine ⟨d.locate m, fun i T Y h y a b z => ?_⟩
  rw [d.locate_read]
  have em : d.M.unary m z =
      d.M.unary (d.transform t) (d.M.unary (d.numbers p q) (d.M.unary r z)) := by
    unfold m PRCode.Model.unary
    rw [d.M.run_at1,d.M.run_at1]
    rfl
  rw [em]
  exact ((d.transform_eval h t (d.numbers_correct h p q y a b _)).named_iff z).trans (e i _ z)

theorem track_codes :
    ∃ f : PRCode 1, ∀ (B T : C.Real) (O : C.Num → C.Num → Prop),
      C.Clauses (source C B) T → Binary C O →
      C.update.lift.Rows (Op.initial C (seed B)) O →
      d.channel f T 0 = positive C O ∧
      d.channel f T 1 = (fun i => C.Avoid (positive C O i)) ∧
      d.channel f T 2 = requirements C O := by
  let _ := d.graphs
  obtain ⟨p,hp⟩ := (present_update C).step (E := source C)
  obtain ⟨q,hq⟩ := seed_turn (C := C)
  obtain ⟨u,a⟩ := d.lookup (plus_turn (C := C)) p q nextIndex
  obtain ⟨v,b⟩ := d.lookup (minus_turn (C := C)) p q nextIndex
  obtain ⟨r,c⟩ := d.lookup (demand_turn (C := C)) p q rowIndex
  refine ⟨dispatch u v r,fun B T O h o t => ?_⟩
  have start (z) := (t.1 z).trans (hq B (source C B) z).symm
  have step (j z) := (t.2 j z).trans (hp B (O j) z).symm
  refine ⟨?_,?_,?_⟩ <;> funext i w <;> apply propext <;> unfold channel
  · rw [show C.numeral 0 = C.zero from rfl,(d.dispatch_eq u v r _).1,a B T O h o start step,
      d.nextIndex_eq,left_pair,right_pair]
    rfl
  · rw [(d.dispatch_eq u v r _).2.1,b B T O h o start step,d.nextIndex_eq,left_pair,right_pair]
    rfl
  · rw [(d.dispatch_eq u v r _).2.2,c B T O h o start step,d.rowIndex_eq,left_pair,right_pair]
    rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
