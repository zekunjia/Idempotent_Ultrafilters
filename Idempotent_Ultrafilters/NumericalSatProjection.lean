module

public import Idempotent_Ultrafilters.NumericalProjection
public import Idempotent_Ultrafilters.SatAll
public import Idempotent_Ultrafilters.SatNames
public import Idempotent_Ultrafilters.SatPair

/-!
# One existential instance of satisfaction gives projection

The free variable is in slot two, the witness in slot one, and their
pair in slot zero. The graph of pairing uses only arithmetic atoms.
Reading the table along a sequence of assignments yields the projection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal

variable {indexed : Bool} (C : Frame indexed) [C.SyntaxLaws]

/-- A table with a definable atomic test for each input suffices. The oracle
for the table need not itself be the input. -/
theorem project_of_tests
    (h : C.NamedOracles) :
    ∀ f : C.Real, ∃ g : C.Real, ∀ i, C.read g i = C.zero ↔
      ∃ j, C.read f (C.pair i j) = C.zero := by
  intro a
  obtain ⟨A,T,p,d,named⟩ := h a
  have graph := (Basic.var C 2).pair (Basic.var C 1) (Basic.var C 0) d
  obtain ⟨f,_,eval⟩ := ((graph.and (Build.prior T) d).ex d 0).ex d 1
  let q := f p
  let v := fun i => C.put C.zero (C.numeral 2) i
  have slots : Poly C [N] (fun e => v e.2) :=
    (Poly.const C.zero).put (Poly.const (C.numeral 2)) Poly.last
  have code : Poly C [N] (fun e => C.pair q (C.trim q (v e.2))) :=
    (Poly.const q).pair ((Poly.const q).trim slots)
  obtain ⟨g,hg⟩ := Poly.to_function (f := fun i => C.read T (C.pair q (C.trim q (v i))))
    (Poly.read T code)
  refine ⟨g,fun i => ?_⟩
  rw [hg]
  refine (eval p _ named (v i)).trans (exists_congr fun j => ?_)
  have h21 := C.numeral_injective.ne (show 2 ≠ 1 by decide)
  have h20 := C.numeral_injective.ne (show 2 ≠ 0 by decide)
  have h10 := C.numeral_injective.ne (show 1 ≠ 0 by decide)
  change (∃ m, C.pair (C.slot 2 _) (C.slot 1 _) = C.slot 0 _ ∧
    C.read a (C.slot 0 (C.put (C.put (v i) (C.numeral 1) j) (C.numeral 0) m)) = C.zero) ↔ _
  simp only [v, slot, rd_put_eq, C.rd_put_ne _ _ _ h20, C.rd_put_ne _ _ _ h21,
    C.rd_put_ne _ _ _ h10, exists_eq_left']

theorem project_of_sat (h : C.SatAll) :
    ∀ f : C.Real, ∃ g : C.Real, ∀ i, C.read g i = C.zero ↔
      ∃ j, C.read f (C.pair i j) = C.zero := by
  apply C.project_of_tests
  intro a
  obtain ⟨T,_,d⟩ := h a
  exact ⟨_,T,_,d,d.initial⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
