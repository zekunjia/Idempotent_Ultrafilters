module

public import Idempotent_Ultrafilters.LambdaOpNum
public import Idempotent_Ultrafilters.LambdaIteration
public import Idempotent_Ultrafilters.LambdaCompileOp

/-! # Iteration with arbitrary internal initial data and parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

theorem Binary.columns {C : Frame indexed} {Y : C.Num → C.Num → Prop} (y : Binary C Y) :
    ∃ t, C.column t = Y := by
  obtain ⟨t,h⟩ := Numeric.abstract (P := fun i => Y (C.left i) (C.right i))
    (y.on Poly.last.left Poly.last.right)
  have e : C.column t = Y := by
    funext i z
    apply propext
    exact (h _).trans (by simp)
  exact ⟨t,e⟩

structure Iterations (C : Frame indexed) : Prop where
  iterate : C.Projects → ∀ {B : C.Num → Prop}, (Numeric C [N] fun e => B e.2) →
    ∀ p : Internal.Truth.Expr, ∃ Y : C.Num → C.Num → Prop, Binary C Y ∧
      (∀ z, Y C.zero z ↔ B z) ∧ ∀ i z, Y (C.succ i) z ↔ C.run B (Y i) p z

namespace Op

variable {C : Frame indexed}

def Rows (p : Op C) (A : C.Num → Prop) (Y : C.Num → C.Num → Prop) : Prop :=
  (∀ z, Y C.zero z ↔ A z) ∧ ∀ r z, Y (C.succ r) z ↔ p.eval (Y r) z

theorem iterate (p : Op C) (hu : C.Projects) (ht : C.Iterations) {A : C.Num → Prop}
    (a : Numeric C [N] fun e => A e.2) :
    ∃ Y, Binary C Y ∧ p.Rows A Y := by
  obtain ⟨B,q,d,b,h⟩ := p.compile A a
  obtain ⟨Y,y,f,g⟩ := ht.iterate hu d q
  exact ⟨fun i z => Y i (C.pair C.zero z),y.on Poly.last.wk ((Poly.const C.zero).pair Poly.last),
    fun z => (f _).trans (b z),fun i z => (g i _).trans (h _ z)⟩

theorem table (p : Op C) (hu : C.Projects) (ht : C.Iterations) {A : C.Num → Prop}
    (a : Numeric C [N] fun e => A e.2) : ∃ t, p.Rows A (C.column t) := by
  obtain ⟨Y,y,f⟩ := p.iterate hu ht a
  obtain ⟨t,e⟩ := y.columns
  exact ⟨t,e.symm ▸ f⟩

end Op

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
