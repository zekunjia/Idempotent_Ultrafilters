module

public import Idempotent_Ultrafilters.ArithmeticBaireProof

/-! # Uniformly pairing two numerical section parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def merge : Subst (N::N::Γ) (N::Γ) := by
  intro σ x
  cases x with
  | zero => exact .app (.prim (Primrec.fst.comp Primrec.unpair)) (.var .zero)
  | succ y =>
    cases y with
    | zero => exact .app (.prim (Primrec.snd.comp Primrec.unpair)) (.var .zero)
    | succ z => exact .var z.succ

theorem merge_ar : ArSubst (Γ := N::N::Γ) merge := by
  constructor
  · intro x
    cases x with
    | zero => exact .prim _ (.var _)
    | succ y => cases y with
      | zero => exact .prim _ (.var _)
      | succ z => exact .var _
  · intro x
    cases x with
    | succ y => cases y with
      | succ z => exact ⟨z.succ,rfl⟩

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v in
theorem merged (i j : C.Num) (p : Form (N::N::Γ)) :
    C.Holds (Assignment.cons (repr C (v.model.pair i j)) e) (p.subst merge) ↔
      C.Holds (Assignment.cons (repr C i) (Assignment.cons (repr C j) e)) p := by
  rw [holds_subst]
  apply holds_congr
  intro σ x
  cases x with
  | zero =>
    change v.model.left (embed C (repr C (v.model.pair i j))) = embed C (repr C i)
    rw [embed_repr,embed_repr,Frame.left_pair]
  | succ y => cases y with
    | zero =>
      change v.model.right (embed C (repr C (v.model.pair i j))) = embed C (repr C j)
      rw [embed_repr,embed_repr,Frame.right_pair]
    | succ z => rfl

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
