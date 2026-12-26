module

public import Idempotent_Ultrafilters.ArithmeticDegreeConstant

/-! # Term evaluation with a distinguished varying real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Ty
variable {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

def Reads (v : C.Framed false) (e : C.Num → Elem C R → Assignment C.tower Γ) :=
  ∀ {j} (x : Var Γ (low j)), Access v j (fun i X => embed C (e i X x))

variable {e : C.Num → Elem C R → Assignment C.tower Γ}

theorem Reads.term (d : Reads v e) (u : v.model.Projects) {t : Term Γ (low k)}
    (a : Numeric t) : Access v k (fun i X => C.val (e i X) t) := by
  induction a with
  | var j => exact d j
  | num n => exact constant_access u (C.numeral n)
  | @prim j f p => exact constant_access u (C.val C.emptyAssignment (.prim j f p))
  | app _ _ ih jh =>
    exact ih (fun i => i) Frame.Poly.last _ jh

theorem Reads.more (d : Reads v e) {r : C.Num → Thread C.tower N}
    (hr : ∀ n, embed C (r n) = n) :
    Reads v (Γ := N::Γ) fun i X => Assignment.cons (r (v.model.right i)) (e (v.model.left i) X) := by
  intro j x
  cases x with
  | here =>
    exact (Frame.Readable.fixed (C := v.model) (x := v.model.right) Frame.Poly.last.right).congr
      fun i _ => (hr (v.model.right i)).symm
  | there x => exact (d x).pull (a := v.model.left) Frame.Poly.last.left

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
