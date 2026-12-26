module

public import Idempotent_Ultrafilters.SatLaws
public import Idempotent_Ultrafilters.SatClip
public import Idempotent_Ultrafilters.LambdaDefFn

/-!
# Arithmetic terms and assignments in the numerical sort

The update and evaluation equations hold for all internal codes and
indices, including indices not represented by standard numerals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal
open scoped Classical

variable (C : Frame indexed)

def rd (s i : C.Num) := C.binary SatLang.read_pr s i

def put (s i m : C.Num) := C.binary writePr (C.pair s i) m

def trim (p s : C.Num) := C.binary SatLang.clip_pr p s

def tv (s t : C.Num) := C.binary SatLang.termVal_pr s t

theorem Computes.put {C : Frame} {y : ℕ → C.Num}
    {s i m : (ℕ → ℕ) → ℕ} {a b c : C.Num}
    (hs : C.Computes y s a) (hi : C.Computes y i b) (hm : C.Computes y m c) :
    C.Computes y (fun x => SatLang.write (s x) (i x) (m x)) (C.put a b c) :=
  ((hs.binary hi Primrec₂.natPair).binary hm writePr).congr
    (fun _ => by simp only [Nat.unpair_pair]) rfl

variable [C.SyntaxLaws]

theorem rd_put (s i m j : C.Num) :
    C.rd (C.put s i m) j = if j = i then m else C.rd s j := by
  cases indexed with
  | false =>
    split
    · subst j; exact C.syntaxRules.writeEq s i m C.zero
    · exact C.syntaxRules.writeNe s i m j ‹_›
  | true =>
    let y := fun k : ℕ => if k = 3 then j else args3 s i m k
    have v := Computes.var C y
    have h := ((v 0).put (v 1) (v 2)).binary (v 3) SatLang.read_pr
    have same := (v 3).eq (v 1)
    split
    · exact (same.imp (h.eq (v 2))).valid (fun x e => by simp [SatLang.read_write,e]) ‹j = i›
    · exact (same.neg.imp (h.eq ((v 0).binary (v 3) SatLang.read_pr))).valid
        (fun x e => by simp [SatLang.read_write,e]) ‹¬ j = i›

@[simp] theorem rd_put_eq (s i m : C.Num) : C.rd (C.put s i m) i = m := by
  rw [rd_put,ite_eq_left rfl]

@[simp] theorem rd_put_ne (s i m : C.Num) {j : C.Num} (h : j ≠ i) :
    C.rd (C.put s i m) j = C.rd s j := by
  rw [rd_put,ite_eq_right h]

@[simp] theorem tv_var (s i : C.Num) :
    C.tv s (C.unary SatLang.var_pr i) = C.rd s i := by
  cases indexed with
  | false => exact C.syntaxRules.variableEq s i C.zero C.zero
  | true =>
    have v := Computes.var C (args2 s i)
    exact (((v 0).binary ((v 1).unary SatLang.var_pr) SatLang.termVal_pr).eq
      ((v 0).binary (v 1) SatLang.read_pr)).valid fun x => SatLang.termVal_var _ _

@[simp] theorem tv_zero (s : C.Num) :
    C.tv s (C.numeral SatLang.zero) = C.zero := by
  cases indexed with
  | false => exact C.syntaxRules.zeroEq s C.zero C.zero C.zero
  | true =>
    have v := Computes.var C (fun _ => s) 0
    exact ((v.binary (Computes.num C _ SatLang.zero) SatLang.termVal_pr).eq
      (Computes.zero C _)).valid fun x => SatLang.termVal_zero _

@[simp] theorem tv_succ (s t : C.Num) :
    C.tv s (C.unary SatLang.succ_pr t) = C.succ (C.tv s t) := by
  cases indexed with
  | false => exact C.syntaxRules.successorEq s t C.zero C.zero
  | true =>
    have v := Computes.var C (args2 s t)
    exact (((v 0).binary ((v 1).unary SatLang.succ_pr) SatLang.termVal_pr).eq
      ((v 0).binary (v 1) SatLang.termVal_pr).succ).valid fun x => SatLang.termVal_succ _ _

@[simp] theorem tv_add (s t u : C.Num) :
    C.tv s (C.binary SatLang.add_pr t u) =
      C.binary Primrec.nat_add (C.tv s t) (C.tv s u) := by
  cases indexed with
  | false => exact C.syntaxRules.sumEq s t u C.zero
  | true =>
    have v := Computes.var C (args3 s t u)
    have a := (v 0).binary (v 1) SatLang.termVal_pr
    have b := (v 0).binary (v 2) SatLang.termVal_pr
    exact (((v 0).binary ((v 1).binary (v 2) SatLang.add_pr) SatLang.termVal_pr).eq
      (a.binary b Primrec.nat_add)).valid fun x => SatLang.termVal_add _ _ _

@[simp] theorem tv_mul (s t u : C.Num) :
    C.tv s (C.binary SatLang.mul_pr t u) =
      C.binary Primrec.nat_mul (C.tv s t) (C.tv s u) := by
  cases indexed with
  | false => exact C.syntaxRules.productEq s t u C.zero
  | true =>
    have v := Computes.var C (args3 s t u)
    have a := (v 0).binary (v 1) SatLang.termVal_pr
    have b := (v 0).binary (v 2) SatLang.termVal_pr
    exact (((v 0).binary ((v 1).binary (v 2) SatLang.mul_pr) SatLang.termVal_pr).eq
      (a.binary b Primrec.nat_mul)).valid fun x => SatLang.termVal_mul _ _ _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Poly

variable {indexed : Bool}

variable {C : Frame indexed} {Γ : Ctx} {s i m : Args C Γ → C.Num}

theorem rd (a : Poly C Γ s) (b : Poly C Γ i) :
    Poly C Γ fun e => C.rd (s e) (i e) := a.binary Internal.SatLang.read_pr b

theorem put (a : Poly C Γ s) (b : Poly C Γ i) (c : Poly C Γ m) :
    Poly C Γ fun e => C.put (s e) (i e) (m e) := (a.pair b).binary Frame.writePr c

theorem trim (a : Poly C Γ s) (b : Poly C Γ i) :
    Poly C Γ fun e => C.trim (s e) (i e) := a.binary Internal.SatLang.clip_pr b

theorem tv (a : Poly C Γ s) (b : Poly C Γ i) :
    Poly C Γ fun e => C.tv (s e) (i e) := a.binary Internal.SatLang.termVal_pr b

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Poly
