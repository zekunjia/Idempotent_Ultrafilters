module

public import Idempotent_Ultrafilters.SatTermGraph

/-! # Binding a witness to the current numerical argument -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

namespace Build

variable {P Q : (C.Num → Prop) → C.Num → Prop}

omit [C.SyntaxLaws] in
theorem iff (a : Build T P) (b : Build T Q) (h : C.Clauses A T) :
    Build T fun Y s => P Y s ↔ Q Y s := by
  apply (((a.and (b.neg h) h).neg h).and ((b.and (a.neg h) h).neg h) h).congr
  intro Y s
  tauto

theorem bind (p : Build T fun Y s => P Y (C.slot 0 s)) (h : C.Clauses A T) :
    Build T fun Y s => ∃ m, P Y (C.pair (C.slot 0 s) m) := by
  have u := (Basic.var C 0).pair (Basic.var C 1) (Basic.var C 2) h
  have e := (Basic.var C 0).eq (Basic.var C 2) h
  apply (((u.and ((e.and p h).ex h 0) h).ex h 2).ex h 1).congr
  intro Y s
  simp only [slot_other _ _ (show 0 ≠ 1 by decide),slot_other _ _ (show 0 ≠ 2 by decide),
    slot_other _ _ (show 1 ≠ 2 by decide),slot_other _ _ (show 2 ≠ 0 by decide),slot_self]
  simp

theorem switched {D : C.Num → Prop} (h : C.Clauses A T)
    (d : Build T fun _ s => D (C.slot 0 s)) :
    Build T fun _ s => D (C.slot 0 s) ↔ C.left (C.slot 0 s) = C.zero := by
  have p := (Graph.left h).compare (Graph.constant h 0) h Eq
    ((Basic.var C 1).eq (Basic.var C 2) h)
  exact d.iff p h

end Build

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
