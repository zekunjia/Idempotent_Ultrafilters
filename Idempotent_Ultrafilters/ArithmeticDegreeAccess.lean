module

public import Idempotent_Ultrafilters.ArithmeticDegreeRealize
public import Idempotent_Ultrafilters.FcTrackedLogic
public import Idempotent_Ultrafilters.LambdaOpenGraph

/-! # Reading arbitrary numerical arities along a varying binary input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Ty
variable {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

def Access (v : C.Framed false) :
    (k : ℕ) → (C.Num → Elem C R → Elem C (low k)) → Prop
  | 0,f => v.model.Readable f
  | n+1,f => ∀ a, v.model.Unary a → ∀ y, v.model.Readable y →
      Access v n (fun i X => apply C 0 (low n) (f (a i) X) (y i X))

theorem Access.pull (d : Access v k f) {a} (ha : v.model.Unary a) :
    Access v k fun i X => f (a i) X := by
  cases k with
  | zero => exact Frame.Readable.pull (C := v.model) d ha
  | succ n =>
    rw [Access] at d ⊢
    exact fun b hb => d (fun i => a (b i)) (Frame.Poly.reindex (x := a) (y := b) ha hb)

theorem insert_number (u : v.model.Projects)
    {g : C.Num → Elem C R → C.Num → Elem C (low k)}
    (d : Access v k fun i X => g (v.model.left i) X (v.model.right i))
    {y} (hy : v.model.Readable y) :
    Access v k fun i X => g i X (y i X) := by
  induction k generalizing y with
  | zero =>
    rw [Access] at d ⊢
    intro a z ha hz
    apply (hy.pull ha).map u (fun n X j => g (a n) X j = z n)
    have h := d (fun i => v.model.pair (a (v.model.left i)) (v.model.right i))
      (fun i => z (v.model.left i))
      ((Frame.Poly.reindex (x := a) (y := v.model.left) ha Frame.Poly.last.left).pair
        Frame.Poly.last.right)
      (Frame.Poly.reindex (x := z) (y := v.model.left) hz Frame.Poly.last.left)
    simpa only [Frame.left_pair,Frame.right_pair] using! h
  | succ n ih =>
    rw [Access] at d ⊢
    intro a ha z hz
    refine ih (g := fun i X j => apply C 0 (low n) (g (a i) X j) (z i X)) ?_ (hy.pull ha)
    have h := d (fun i => v.model.pair (a (v.model.left i)) (v.model.right i))
      ((Frame.Poly.reindex (x := a) (y := v.model.left) ha Frame.Poly.last.left).pair
        Frame.Poly.last.right) _ (hz.pull (i := v.model.left) Frame.Poly.last.left)
    simpa only [Frame.left_pair,Frame.right_pair] using! h

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
