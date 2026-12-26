module

public import Idempotent_Ultrafilters.ArithmeticDegreeReads

/-! # Disjoint approximation through number quantification -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Ty
variable {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

theorem Reads.formula {e : C.Num → Elem C R → Assignment C.tower Γ}
    (a : Reads v e) (u : v.model.Projects) {p : Form Γ} (h : Elementary p) :
    v.model.Approx (fun i X => C.Holds (e i X) p) := by
  induction h with
  | eq f g =>
    have x := a.term u f
    have y := a.term u g
    rw [Access] at x y
    exact (x.eq y u).congr fun _ _ _ => holds_eq.symm
  | bot =>
    have t : v.model.Approx (fun _ _ => False) :=
      Frame.Approx.fixed
        ((Frame.Numeric.zero (Frame.Poly.const v.model.zero)).neg.congr fun _ => by simp)
    exact t.congr fun _ _ _ => (iff_false_intro holds_bot).symm
  | imp _ _ ih jh => exact ((ih a).imp (jh a) u).congr fun _ _ _ => holds_imp.symm
  | and _ _ ih jh => exact ((ih a).conj (jh a)).congr fun _ _ _ => holds_and.symm
  | @ex _ q b ih =>
    choose r hr using embed_surjective C N
    refine (Frame.Approx.ex u (fun n X j => C.Holds (Assignment.cons (r j) (e n X)) q)
      (ih (a.more hr))).congr ?_
    intro n X _
    erw [holds_ex, (embed_surjective C N).exists]
    exact exists_congr fun i => replug (e n X) b (hr _)
  | @all _ q b ih =>
    choose r hr using embed_surjective C N
    refine (Frame.Approx.all u (fun n X j => C.Holds (Assignment.cons (r j) (e n X)) q)
      (ih (a.more hr))).congr ?_
    intro n X _
    erw [holds_all, (embed_surjective C N).forall]
    exact forall_congr' fun i => replug (e n X) b (hr _)

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
