module

public import Idempotent_Ultrafilters.NumericalEmit

/-! # Uniform generation of the query instructions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame} {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal Encodable

namespace Uniform

variable {x y : RegisterMap}

theorem one (a : Uniform x) (b : ℕ) : Uniform fun D n => D.traceOne (x D n) b :=
  a.unary (traceOne_pr b)

theorem two (a : Uniform x) (b : Uniform y) :
    Uniform fun D n => D.traceTwo (x D n) (y D n) 1 1 :=
  a.binary b (traceTwo_pr 1 1)

theorem empty : Uniform fun D _ => D.traceEmpty :=
  num (encode ([] : Jump.Trace))

theorem reject : Uniform fun D _ => D.refuse :=
  (num 0).binary (num 0) (traceTwo_pr 0 1)

theorem emit {loc : {indexed : Bool} → (D : Frame indexed) → D.Num → D.Num → D.Num}
    (g : ∀ {p : RegisterMap}, Uniform p → Uniform fun D n => loc D n (p D n))
    (a : Uniform x) (b : Uniform y) :
    Uniform fun D n => D.emit (loc D n) (x D n) (y D n) := by
  have tag := a.right.left.left
  have t := a.right.left.right
  have s := a.right.right
  have l := s.tv t.left
  have r := s.tv t.right
  exact a.left.branch ((g a).one 1) <|
    tag.equal (num 0) (l.equal r empty reject) <|
    tag.equal (num 1) (l.less r empty reject) <|
    tag.equal (num 3) ((g (t.cell s)).one 0) <|
    tag.equal (num 4) ((g (t.left.cell s)).two (g (t.right.cell s))) <|
    tag.equal (num 5) ((g (t.right.cell (s.put t.left b))).one 1)
      ((g ((num 0).pair (s.tv t))).one 1)

end Uniform

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
