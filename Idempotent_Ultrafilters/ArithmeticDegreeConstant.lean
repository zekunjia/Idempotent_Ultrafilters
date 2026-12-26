module

public import Idempotent_Ultrafilters.ArithmeticDegreeAccess

/-! # Substitution of readable inputs into finite-arity parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Ty
variable {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

theorem access_of_tracks (u : v.model.Projects) {g : C.Num → Elem C (low k)}
    (d : Tracks v [Lambda.N] (fun w => g w.2)) :
    Access v k fun i _ => g i := by
  induction k with
  | zero => exact Frame.Readable.fixed (C := v.model) (x := g) d.poly
  | succ n ih =>
    rw [Access]
    intro a ha y hy
    apply insert_number u (g := fun i _ z => apply C 0 (low n) (g (a i)) z) _ hy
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

theorem constant_access (u : v.model.Projects) (x : Elem C (low k)) :
    Access v k fun _ _ => x :=
  access_of_tracks u (g := fun _ => x) (Tracks.const x)

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
