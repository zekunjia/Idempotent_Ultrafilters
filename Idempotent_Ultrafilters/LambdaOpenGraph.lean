module

public import Idempotent_Ultrafilters.LambdaOpenAtoms
public import Idempotent_Ultrafilters.LambdaOpenLogic

/-! # Reading a numerical function on generic inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed}

/-- A polynomial in one number, with arbitrary fixed parameters. -/
abbrev Unary (C : Frame indexed) (f : C.Num → C.Num) : Prop :=
  Poly C [N] (fun v => f v.2)

/-- The index and the desired value may both depend on the input register. -/
def Readable (C : Frame indexed) (f : C.Num → C.Real → C.Num) :=
  ∀ i z, C.Unary i → C.Unary z → C.Approx fun n X => f (i n) X = z n

namespace Readable

variable {f g : C.Num → C.Real → C.Num}

theorem fixed {x : C.Num → C.Num} (d : C.Unary x) : C.Readable fun i _ => x i :=
  fun i _ a b => Approx.fixed (Numeric.eq (Poly.reindex (x := x) (y := i) d a) b)

theorem congr (h : C.Readable f) (e : ∀ i X, f i X = g i X) : C.Readable g :=
  fun i z a b => (h i z a b).congr fun _ _ _ => by rw [e]

theorem map (h : C.Readable f) (hu : C.Projects) (B : C.Num → C.Real → C.Num → Prop)
    (s : C.Approx fun i X => B (C.left i) X (C.right i)) :
    C.Approx fun i X => B i X (f i X) := by
  apply (Approx.ex hu (fun i X z => f i X = z ∧ B i X z)
    ((h C.left C.right Poly.last.left Poly.last.right).conj s)).congr
  exact fun _ _ _ => by simp

theorem pull (h : C.Readable f) {i : C.Num → C.Num} (d : C.Unary i) :
    C.Readable fun n X => f (i n) X :=
  fun j z a b => h (fun m => i (j m)) z (Poly.reindex (x := i) (y := j) d a) b

theorem unary (h : C.Readable f) (hu : C.Projects) (k : C.Num → C.Num)
    (d : C.Unary k) : C.Readable fun i X => k (f i X) := by
  intro i z a b
  apply (h.pull a).map hu (fun n _ y => k y = z n)
  exact Approx.fixed (Numeric.eq (Poly.reindex (x := k) (y := C.right) d Poly.last.right)
    (Poly.reindex (x := z) (y := C.left) b Poly.last.left))

theorem eq (h : C.Readable f) (g' : C.Readable g) (hu : C.Projects) :
    C.Approx fun i X => f i X = g i X := by
  apply g'.map hu (fun n X y => f n X = y)
  exact h C.left C.right Poly.last.left Poly.last.right

theorem binary (h : C.Readable f) (g' : C.Readable g) (hu : C.Projects)
    {b : ℕ → ℕ → ℕ} (d : Primrec₂ b) :
    C.Readable fun i X => C.binary d (f i X) (g i X) := by
  intro i z a t
  apply (h.pull a).map hu (fun n X y => C.binary d y (g (i n) X) = z n)
  apply ((g'.pull a).pull (i := C.left) Poly.last.left).map hu
    (fun n _ y => C.binary d (C.right n) y = z (C.left n))
  exact Approx.fixed (Numeric.eq (Poly.last.left.right.binary d Poly.last.right)
    (Poly.reindex (x := z) (y := fun n => C.left (C.left n)) t Poly.last.left.left))

theorem lookup (h : C.Readable f) (hu : C.Projects) :
    C.Readable fun i X => C.read X (f i X) := by
  intro i z a t
  apply (h.pull a).map hu (fun n X y => C.read X y = z n)
  exact Approx.read (x := C.right) (y := fun n => z (C.left n)) Poly.last.right
    (Poly.reindex (x := z) (y := C.left) t Poly.last.left)

end Readable

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
