module

public import Idempotent_Ultrafilters.LambdaBareAtoms

/-! # First-order formulas have an internal open representation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

theorem Arithmetic.cover {e : C.Num → Elem C R → Assignment C.tower Γ}
    {p : Form Γ} (h : Arithmetic p) (g : ReadEnv C e) (L : Expansion := defaultExpansion) :
    C.Covered fun i x => C.Holds (e i x) (p.expand L) := by
  induction h with
  | eq ha hb => exact ((g.term ha L).eq (g.term hb L)).congr fun _ _ _ => Chain.holds_eq.symm
  | bot =>
    exact (Chain.Covered.trivial_plan False).congr fun _ _ _ =>
      (iff_false_intro Chain.holds_bot).symm
  | imp _ _ ih jh =>
    exact ((ih g).imp (jh g)).congr fun _ _ _ => Chain.holds_imp.symm
  | and _ _ ih jh =>
    exact ((ih g).and (jh g)).congr fun _ _ _ => Chain.holds_and.symm
  | @ex Γ p _ ih =>
    apply (Chain.Covered.ex
      (V := fun i x n => C.Holds (Assignment.cons (repr C n) (e i x)) (p.expand L))
      (ih g.next)).congr
    exact fun _ _ _ => Chain.exists_num.symm
  | @all Γ p _ ih =>
    apply (Chain.Covered.all
      (V := fun i x n => C.Holds (Assignment.cons (repr C n) (e i x)) (p.expand L))
      (ih g.next)).congr
    exact fun _ _ _ => Chain.all_num.symm

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
