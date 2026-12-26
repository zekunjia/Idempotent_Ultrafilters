module

public import Idempotent_Ultrafilters.SatJoin
public import Idempotent_Ultrafilters.SatSyntax
public import Idempotent_Ultrafilters.SatOpCheck

/-! # Membership in a satisfaction set at a valid formula and assignment code -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- The assignment has exactly the domain specified by its formula. -/
def isCode (n : Term Γ N) : Form Γ :=
  let p := Term.app (.prim (Primrec.fst.comp Primrec.unpair)) n
  let s := Term.app (.prim (Primrec.snd.comp Primrec.unpair)) n
  .eq (.app (.app (.bin Internal.SatLang.clip_pr) p) s) s

def satisfied (B X : Term Γ R) (n : Term Γ N) : Form Γ :=
  .ex R (.and (satisfies (interleave B X).wk (.var .zero))
    (.eq (.app (.var .zero) n.wk) .zero))

namespace Chain

open Frame

variable {C : Chain} {e : Assignment C.tower Γ}

namespace Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  (v : C.Framed indexed) {e : Assignment C.tower Γ}

theorem holds_isCode (n : Term Γ N) : C.Holds e (isCode n) ↔ v.model.Valid (C.val e n) :=
  holds_eq

theorem holds_satisfied (B X : Term Γ R) (n : Term Γ N) (d : v.model.Valid (C.val e n)) :
    C.Holds e (satisfied B X n) ↔ asserts (C := v.model) (C.val e B) (C.val e n) (C.val e X) := by
  have eq : (fun z => apply C (C.val e (interleave B X)) z = C.zero) =
      v.model.mixed (C.val e B) (C.val e X) :=
    _root_.funext fun i => propext (v.val_interleave B X i)
  rw [satisfied, holds_ex,asserts_valid _ _ d,(embed_surjective C R).exists]
  apply exists_congr
  intro t
  rw [holds_and,v.holds_satisfies,holds_eq,val_app,val_wk,val_wk,val_zero,eq]
  exact Iff.rfl

end Framed

theorem holds_isCode (n : Term Γ N) : C.Holds e (isCode n) ↔ C.frame.Valid (C.val e n) :=
  C.indexedFrame.holds_isCode n

theorem holds_satisfied (B X : Term Γ R) (n : Term Γ N) (d : C.frame.Valid (C.val e n)) :
    C.Holds e (satisfied B X n) ↔ asserts (C := C.frame) (C.val e B) (C.val e n) (C.val e X) :=
  C.indexedFrame.holds_satisfied B X n d

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
