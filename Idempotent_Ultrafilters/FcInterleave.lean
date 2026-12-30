module

public import Idempotent_Ultrafilters.FcFrame
public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.SatMixBase

/-! # Even and odd columns using constant and distribution combinators -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Ty

variable {Γ : Ctx}

def compReal (B X : Term Γ R) : Term Γ R :=
  Term.dist (Term.constant 0 B) X

def zipReal {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (B X : Term Γ R) : Term Γ R :=
  Term.dist (Term.dist (Term.constant 0 (bin f h)) B) X

section

variable {rules : ArithmeticRules} {C : Chain rules} {a : Assignment C.tower Γ}

theorem val_compReal (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (compReal B X)) n =
      apply C 0 N (C.val a B) (apply C 0 N (C.val a X) n) :=
  C.compose_app (C.val a B) (C.val a X) n

theorem val_zipReal {f : ℕ → ℕ → ℕ} (h : Primrec₂ f)
    (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (zipReal h B X)) n =
      C.binary h (apply C 0 N (C.val a B) n) (apply C 0 N (C.val a X) n) :=
  C.zip_app (C.bin h) (C.val a B) (C.val a X) n

end

def joinTerm (B X : Term Γ R) : Term Γ R :=
  let i := un _ (Primrec.fst.comp Primrec.unpair)
  let j := un _ (Primrec.snd.comp Primrec.unpair)
  zipReal Lambda.Search.pickPrim
    (zipReal Primrec₂.natPair (compReal B j) (compReal X j)) i

def interleave (B X : Term Γ R) : Term Γ R :=
  sign (compReal (joinTerm B X) (un _ Lambda.Henkin.Frame.mixPr))

namespace Chain

namespace Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {a : Assignment C.tower Γ} (d : C.Framed indexed)

theorem val_joinTerm (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (joinTerm B X)) n = C.zero ↔
      d.model.joined (C.val a B) (C.val a X) n := by
  simp only [joinTerm, val_zipReal, val_compReal]
  exact d.model.pick_zero_iff (d.model.left n)
    (apply C 0 N (C.val a B) (d.model.right n))
    (apply C 0 N (C.val a X) (d.model.right n))

theorem interleave_bits (B X : Term Γ R) : d.model.Bits (C.val a (interleave B X)) := by
  intro n
  change d.model.LE (apply C 0 N (C.val a (interleave B X)) n) _
  erw [interleave,val_sign (C := C) (e := a) _ n]
  exact d.model.sign_bound _

theorem val_interleave (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (interleave B X)) n = C.zero ↔
      d.model.mixed (C.val a B) (C.val a X) n := by
  rw [interleave, val_sign, val_compReal]
  exact (d.model.min_one _).trans (d.val_joinTerm (a := a) B X (C.unary Lambda.Henkin.Frame.mixPr n))

end Framed

variable {C : Chain} {a : Assignment C.tower Γ}

theorem val_joinTerm (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (joinTerm B X)) n = C.zero ↔
      C.frame.joined (C.val a B) (C.val a X) n :=
  C.indexedFrame.val_joinTerm B X n

theorem val_interleave (B X : Term Γ R) (n : C.Num) :
    apply C 0 N (C.val a (interleave B X)) n = C.zero ↔
      C.frame.mixed (C.val a B) (C.val a X) n :=
  C.indexedFrame.val_interleave B X n

end Chain

end Idempotent_Ultrafilters.Higher.Fc.Henkin
