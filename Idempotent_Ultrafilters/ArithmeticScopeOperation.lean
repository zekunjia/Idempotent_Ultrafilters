module

public import Idempotent_Ultrafilters.LambdaOpRows
public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.LambdaOpenGraph

/-!
# Exact computations on the predicate of the previous row

A binary real is available to an operation only by its zero predicate.
Graph tests allow the operation to evaluate nested point queries, including
ones whose indices themselves depend on the real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

variable {indexed : Bool} {C : Frame indexed}

def ComputesRow (C : Frame indexed) (P : C.Num → C.Real → Prop) : Prop :=
  ∃ p : Op C, ∀ (X : C.Real), C.Bits X → ∀ z,
    p.eval (fun n => C.read X n = C.zero) z ↔ P z X

namespace ComputesRow

variable {P Q : C.Num → C.Real → Prop}

theorem congr (d : ComputesRow C P) (e : ∀ z X, P z X ↔ Q z X) : ComputesRow C Q := by
  obtain ⟨p,h⟩ := d
  exact ⟨p,fun X b z => (h X b z).trans (e z X)⟩

theorem test {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2) :
    ComputesRow C fun z _ => P z := ⟨.test P d,fun _ _ _ => Iff.rfl⟩

theorem fixed {f g : C.Num → C.Num} (a : C.Unary f) (b : C.Unary g) :
    ComputesRow C fun z _ => f z = g z := test (Numeric.eq a b)

theorem neg (d : ComputesRow C P) : ComputesRow C fun z X => ¬ P z X := by
  obtain ⟨p,h⟩ := d
  exact ⟨.neg p,fun X b z => not_congr (h X b z)⟩

theorem both (d : ComputesRow C P) (e : ComputesRow C Q) :
    ComputesRow C fun z X => P z X ∧ Q z X := by
  obtain ⟨p,h⟩ := d
  obtain ⟨q,k⟩ := e
  exact ⟨.conj p q,fun X b z => and_congr (h X b z) (k X b z)⟩

theorem imp (d : ComputesRow C P) (e : ComputesRow C Q) :
    ComputesRow C fun z X => P z X → Q z X :=
  (d.both e.neg).neg.congr fun _ _ => by tauto

theorem pre (d : ComputesRow C P) {f : C.Num → C.Num} (a : C.Unary f) :
    ComputesRow C fun z X => P (f z) X := by
  obtain ⟨p,h⟩ := d
  exact ⟨.pre f a p,fun X b z => h X b (f z)⟩

theorem ex {P : C.Num → C.Real → C.Num → Prop}
    (d : ComputesRow C fun z X => P (C.left z) X (C.right z)) :
    ComputesRow C fun z X => ∃ i, P z X i := by
  obtain ⟨p,h⟩ := d
  exact ⟨.ex p,fun X b z => exists_congr fun i => by simpa using h X b (C.pair z i)⟩

theorem all {P : C.Num → C.Real → C.Num → Prop}
    (d : ComputesRow C fun z X => P (C.left z) X (C.right z)) :
    ComputesRow C fun z X => ∀ i, P z X i :=
  (ex (P := fun z X i => ¬ P z X i) d.neg).neg.congr fun _ _ => by simp

theorem lookup {f g : C.Num → C.Num} (a : C.Unary f) (b : C.Unary g) :
    ComputesRow C fun z X => C.read X (f z) = g z := by
  have rd : ComputesRow C fun z X => C.read X (f z) = C.zero :=
    ⟨.pre f a .read,fun _ _ _ => Iff.rfl⟩
  have eq := fixed b (g := fun _ => C.zero) (.const _)
  have le := test (P := fun z => C.LE (g z) (C.succ C.zero)) (Poly.le b (.const _))
  obtain ⟨p,h⟩ := le.both ((rd.imp eq).both (eq.imp rd))
  refine ⟨p,fun X x z => (h X x z).trans ?_⟩
  exact ⟨fun ⟨u,v,w⟩ => bits_eq (x _) u ⟨v,w⟩,
    fun e => ⟨e ▸ x _,fun k => e ▸ k,fun k => e.symm ▸ k⟩⟩

end ComputesRow

def ComputesTerm (C : Frame indexed) (f : C.Num → C.Real → C.Num) :=
  ComputesRow C fun z X => f (C.left z) X = C.right z

namespace ComputesTerm

variable {f g : C.Num → C.Real → C.Num}

theorem base {v : C.Num → C.Num} (d : C.Unary v) : ComputesTerm C fun i _ => v i :=
  ComputesRow.fixed (f := fun z => v (C.left z)) (g := C.right)
    (Poly.reindex (x := v) (y := C.left) d Poly.last.left) Poly.last.right

theorem congr (d : ComputesTerm C f) (e : ∀ z X, f z X = g z X) : ComputesTerm C g :=
  (show f = g from funext fun z => funext (e z)) ▸ d

theorem test (d : ComputesTerm C f) {i v : C.Num → C.Num} (a : C.Unary i) (b : C.Unary v) :
    ComputesRow C fun z X => f (i z) X = v z :=
  (ComputesRow.pre d (f := fun z => C.pair (i z) (v z)) (Poly.pair a b)).congr
    fun _ _ => by simp

theorem bind (d : ComputesTerm C f) {P : C.Num → C.Real → C.Num → Prop}
    (q : ComputesRow C fun z X => P (C.left z) X (C.right z)) :
    ComputesRow C fun z X => P z X (f z X) :=
  (ComputesRow.ex (P := fun z X i => f z X = i ∧ P z X i) (ComputesRow.both d q)).congr
    fun _ _ => by simp

theorem equal (d : ComputesTerm C f) (e : ComputesTerm C g) :
    ComputesRow C fun z X => f z X = g z X :=
  e.bind (P := fun z X i => f z X = i) d

theorem reindex (d : ComputesTerm C f) {i : C.Num → C.Num} (a : C.Unary i) :
    ComputesTerm C fun z X => f (i z) X :=
  d.test (i := fun z => i (C.left z)) (v := C.right)
    (Poly.reindex (x := i) (y := C.left) a Poly.last.left) Poly.last.right

theorem map (d : ComputesTerm C f) {v : C.Num → C.Num} (a : C.Unary v) :
    ComputesTerm C fun z X => v (f z X) :=
  (d.reindex (i := C.left) Poly.last.left).bind
    (P := fun z _ w => v w = C.right z)
    (ComputesRow.fixed (f := fun z => v (C.right z)) (g := fun z => C.right (C.left z))
      (Poly.reindex (x := v) (y := C.right) a Poly.last.right) Poly.last.left.right)

theorem binary (d : ComputesTerm C f) (e : ComputesTerm C g)
    {v : ℕ → ℕ → ℕ} (r : Primrec₂ v) :
    ComputesTerm C fun z X => C.binary r (f z X) (g z X) :=
  (d.reindex (i := C.left) Poly.last.left).bind
    (P := fun z X w => C.binary r w (g (C.left z) X) = C.right z)
    ((e.reindex (i := fun z => C.left (C.left z)) Poly.last.left.left).bind
      (P := fun z _ w => C.binary r (C.right z) w = C.right (C.left z))
      (ComputesRow.fixed (f := fun z => C.binary r (C.right (C.left z)) (C.right z))
        (g := fun z => C.right (C.left (C.left z)))
        (Poly.last.left.right.binary r Poly.last.right) Poly.last.left.left.right))

theorem read (d : ComputesTerm C f) :
    ComputesTerm C fun z X => C.read X (f z X) :=
  (d.reindex (i := C.left) Poly.last.left).bind
    (P := fun z X w => C.read X w = C.right z)
    (ComputesRow.lookup (f := C.right) (g := fun z => C.right (C.left z))
      Poly.last.right Poly.last.left.right)

end ComputesTerm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
