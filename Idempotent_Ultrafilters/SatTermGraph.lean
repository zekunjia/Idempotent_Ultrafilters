module

public import Idempotent_Ultrafilters.SatProjections

/-! # Interpreting every arithmetic template term by its graph -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

namespace Graph

variable {f g : C.Num → C.Num}

theorem value (h : C.Clauses A T) (t : Internal.Truth.Term) : Graph T (C.value t) := by
  induction t with
  | arg => simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using id h
  | num i => simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using constant h i
  | add a b ih jh =>
    simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using ih.binary jh h (C.binary Primrec.nat_add)
      (fun k l j => ((Basic.var C k).add (Basic.var C l)).eq (Basic.var C j) h)
  | mul a b ih jh =>
    simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using ih.binary jh h (C.binary Primrec.nat_mul)
      (fun k l j => ((Basic.var C k).mul (Basic.var C l)).eq (Basic.var C j) h)
  | pair a b ih jh =>
    simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using ih.binary jh h C.pair
      (fun k l j => (Basic.var C k).pair (Basic.var C l) (Basic.var C j) h)
  | left a ih => simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using (left h).comp ih h
  | right a ih => simpa only [Graph,value_arg,value_num,value_add,value_mul,value_pair,value_left,value_right] using (right h).comp ih h

theorem compare (a : Graph T f) (b : Graph T g) (h : C.Clauses A T)
    (test : C.Num → C.Num → Prop)
    (d : Build T fun _ s => test (C.slot 1 s) (C.slot 2 s)) :
    Build T fun _ s => test (f (C.slot 0 s)) (g (C.slot 0 s)) := by
  apply ((((a 0 1).and ((b 0 2).and d h) h).ex h 2).ex h 1).congr
  intro _ s
  simp only [slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
    slot_other _ _ (show 1 ≠ 2 by decide),slot_self]
  simp

theorem use (a : Graph T f) (h : C.Clauses A T) {P : (C.Num → Prop) → C.Num → Prop}
    (b : Build T fun Y s => P Y (C.slot 0 s)) :
    Build T fun Y s => P Y (f (C.slot 0 s)) := by
  have e := (Basic.var C 0).eq (Basic.var C 1) h
  apply (((a 0 1).and ((e.and b h).ex h 0) h).ex h 1).congr
  intro Y s
  simp only [slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 1 ≠ 0 by decide),
    slot_self]
  simp

end Graph

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
