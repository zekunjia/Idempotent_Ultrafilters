module

public import Idempotent_Ultrafilters.ArithmeticScopeOperation
public import Idempotent_Ultrafilters.FcTrackedLogic

/-! # Exact evaluation of finite-arity arithmetic as a row operation

The varying input is accessed only through its zero predicate. To allow
partial application of arbitrary finite-arity primitive symbols, the
inductive invariant accepts any sequence of computed arguments after
any numerical reindexing.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Row

open Chain Ty
open Lambda.Henkin (Frame)
open Lambda.Henkin.Frame.Scope

variable {Γ : Ctx} {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

def Exact (v : C.Framed false) :
    (k : ℕ) → (C.Num → Elem C R → Elem C (low k)) → Prop
  | 0,f => ComputesTerm v.model f
  | n+1,f => ∀ a, v.model.Unary a → ∀ y, ComputesTerm v.model y →
      Exact v n (fun i X => apply C 0 (low n) (f (a i) X) (y i X))

theorem Exact.pull (d : Exact v k f) {a} (ha : v.model.Unary a) :
    Exact v k fun i X => f (a i) X := by
  cases k with
  | zero => exact ComputesTerm.reindex (C := v.model) d ha
  | succ n =>
    rw [Exact] at d ⊢
    exact fun b hb => d (fun i => a (b i)) (Frame.Poly.reindex (x := a) (y := b) ha hb)

theorem insert {g : C.Num → Elem C R → C.Num → Elem C (low k)}
    (d : Exact v k fun i X => g (v.model.left i) X (v.model.right i))
    {y} (hy : ComputesTerm v.model y) :
    Exact v k fun i X => g i X (y i X) := by
  induction k generalizing y with
  | zero =>
    rw [Exact] at d ⊢
    apply (hy.reindex (i := v.model.left) Frame.Poly.last.left).bind
      (P := fun z X w => g (v.model.left z) X w = v.model.right z)
    have h := d.test
      (i := fun z => v.model.pair (v.model.left (v.model.left z)) (v.model.right z))
      (v := fun z => v.model.right (v.model.left z))
      (Frame.Poly.last.left.left.pair Frame.Poly.last.right) Frame.Poly.last.left.right
    simpa only [Frame.left_pair,Frame.right_pair] using! h
  | succ n ih =>
    rw [Exact] at d ⊢
    intro a ha z hz
    refine ih (g := fun i X j => apply C 0 (low n) (g (a i) X j) (z i X)) ?_ (hy.reindex ha)
    have h := d (fun i => v.model.pair (a (v.model.left i)) (v.model.right i))
      ((Frame.Poly.reindex (x := a) (y := v.model.left) ha Frame.Poly.last.left).pair
        Frame.Poly.last.right) _ (hz.reindex (i := v.model.left) Frame.Poly.last.left)
    simpa only [Frame.left_pair,Frame.right_pair] using! h

theorem exact_of_tracks {g : C.Num → Elem C (low k)}
    (d : Tracks v [Lambda.N] (fun w => g w.2)) :
    Exact v k fun i _ => g i := by
  induction k with
  | zero => exact ComputesTerm.base (C := v.model) (v := g) d.poly
  | succ n ih =>
    rw [Exact]
    intro a ha y hy
    apply insert (g := fun i _ z => apply C 0 (low n) (g (a i)) z) _ hy
    apply ih
    have p := Frame.Poly.reindex (x := a) (y := v.model.left) ha Frame.Poly.last.left
    have q : Tracks v [Lambda.N] (fun w => g (a (v.model.left w.2))) := by
      intro s hs
      apply d (fun i => ((),a (v.model.left (s i).2)))
      intro t x
      cases x with
      | zero => exact p s hs
      | succ x => nomatch x
    have r : v.model.Unary v.model.right := Frame.Poly.last.right
    have arg : Tracks v [Lambda.N] (k := 0) (fun a => v.model.right a.2) := by
      intro s hs
      exact r s hs
    exact Tracks.app (d := v) (D := [Lambda.N])
      (v := fun w => g (a (v.model.left w.2))) (x := fun w => v.model.right w.2) q arg

theorem const (x : Elem C (low k)) : Exact v k fun _ _ => x :=
  exact_of_tracks (g := fun _ => x) (Tracks.const x)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Row
