module

public import Idempotent_Ultrafilters.SatQuantifier

/-! # Compiling an arithmetic expression with one predicate placeholder -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

theorem Clauses.translate {D : C.Num → Prop} (h : C.Clauses D T)
    (base : Build T fun _ s => A (C.slot 0 s)) (p : Internal.Truth.Expr) :
    Build T fun Y s => C.run A Y p (C.slot 0 s) := by
  induction p with
  | eq t u =>
    simp only [run]
    exact (Graph.value h t).compare (Graph.value h u) h Eq
      ((Basic.var C 1).eq (Basic.var C 2) h)
  | lt t u =>
    simp only [run]
    exact (Graph.value h t).compare (Graph.value h u) h C.LT
      ((Basic.var C 1).lt (Basic.var C 2) h)
  | probe t =>
    simp only [run]
    exact (Graph.value h t).use h (P := fun _ => A) base
  | switched t =>
    simp only [run]
    exact (Graph.value h t).use h (P := fun _ z => A z ↔ C.left z = C.zero) (.switched h base)
  | prev t =>
    simp only [run]
    exact (Graph.value h t).use h (P := fun Y => Y) (.prior T)
  | neg p ih => simp only [run]; exact ih.neg h
  | conj p q ih jh => simp only [run]; exact ih.and jh h
  | ex p ih =>
    simp only [run]
    exact Build.bind (P := fun Y => C.run A Y p) ih h
  | atArg t p ih =>
    simp only [run]
    exact (Graph.value h t).use h (P := fun Y => C.run A Y p) ih

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
