module

public import Idempotent_Ultrafilters.LambdaComplement

/-! # Existential projection from search in a lambda chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {C : Chain} {u : Elem C F}

theorem Free.frameFree (hu : C.Free u) : C.frame.Free u := by
  refine ⟨⟨?_⟩,hu.opposite⟩
  intro f
  obtain ⟨m,search⟩ := hu.search
  have rows : Poly C [N,N] (fun v => apply C f (C.binary Primrec₂.natPair v.1.2 v.2)) :=
    (Poly.const f).app (((Poly.const (C.bin Primrec₂.natPair)).app Poly.last.wk).app Poly.last)
  obtain ⟨r,hr,eq⟩ := rows.curry
  obtain ⟨g,_,eg⟩ := (hr.app ((Poly.const m).app hr)).curry
  refine ⟨g (),fun i => ?_⟩
  change apply C (g ()) i = C.zero ↔ ∃ j, apply C f (C.binary Primrec₂.natPair i j) = C.zero
  rw [eg () i]
  constructor
  · intro h
    exact ⟨_,(eq ((),i) _).symm.trans h⟩
  · rintro ⟨j,hj⟩
    exact search _ ⟨j,(eq ((),i) j).trans hj⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
