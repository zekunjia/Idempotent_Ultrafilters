module

public import Idempotent_Ultrafilters.FcBounded
public import Idempotent_Ultrafilters.FcCodedQueries
public import Idempotent_Ultrafilters.LambdaBaireInternal

/-! # Prefix and hitting predicates at degree two -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

def initial (p q : Term Γ N) : Form Γ :=
  isZero (test₂ _ Lambda.Henkin.Word.extendsB_pr p q)

def hits (X t : Term Γ R) (i : Term Γ N) : Form Γ :=
  .ex N (.and (VarTree.wordAt X.wk (.var .here)) (lookup t.wk i.wk (.var .here)))

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v

theorem holds_initial (p q : Term Γ N) :
    C.Holds e (initial p q) ↔ v.model.Prefix (C.val e p) (C.val e q) :=
  holds_eq (x := test₂ _ Lambda.Henkin.Word.extendsB_pr p q) (y := .num 0)

theorem holds_hits (X t : Term Γ R) (i : Term Γ N) :
    C.Holds e (hits X t i) ↔ v.model.Hits (C.val e X) (v.model.column (C.val e t) (C.val e i)) := by
  rw [hits,holds_ex]
  erw [Frame.Hits,v.numbers.exists]
  apply exists_congr
  intro p
  rw [holds_and,VarTree.holds_wordAt_in v,v.holds_lookup,val_wk,val_wk,val_wk]
  rfl

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
