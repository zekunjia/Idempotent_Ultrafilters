module

public import Idempotent_Ultrafilters.SatDomainLaws
public import Idempotent_Ultrafilters.SatNum

/-!
# Restricting assignments in a chain

Subformula restriction commutes with updating a bound variable. At an
atomic formula, each operand depends only on the retained coordinates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal.SatLang

variable (C : Frame indexed) [C.DomainLaws]

@[simp] theorem trim_self (p s : C.Num) : C.trim p (C.trim p s) = C.trim p s := by
  cases indexed with
  | false => exact C.domainRules.again p s C.zero C.zero
  | true =>
    have a := Computes.var C (args2 p s)
    have v := (a 0).binary (a 1) clip_pr
    exact (((a 0).binary v clip_pr).eq v).valid fun _ => clip_self _ _

@[simp] theorem trim_neg (p s : C.Num) :
    C.trim p (C.trim (C.pair (C.numeral 3) p) s) = C.trim p s := by
  cases indexed with
  | false => exact C.domainRules.negative p s C.zero C.zero
  | true =>
    have a := Computes.var C (args2 p s)
    have v := ((Computes.num C _ 3).binary (a 0) Primrec₂.natPair).binary (a 1) clip_pr
    exact (((a 0).binary v clip_pr).eq ((a 0).binary (a 1) clip_pr)).valid
      fun _ => clip_neg _ _

private theorem trim_both (p q s : C.Num) :
    let v := C.trim (C.pair (C.numeral 4) (C.pair p q)) s
    C.trim p v = C.trim p s ∧ C.trim q v = C.trim q s := by
  cases indexed with
  | false => exact C.domainRules.both p q s C.zero
  | true =>
    have a := Computes.var C (args3 p q s)
    have b := (Computes.num C _ 4).binary ((a 0).binary (a 1) Primrec₂.natPair) Primrec₂.natPair
    have v := b.binary (a 2) clip_pr
    have e := fun i => ((a i).binary v clip_pr).eq ((a i).binary (a 2) clip_pr)
    exact ((e 0).and (e 1)).valid fun _ => ⟨clip_left _ _ _, clip_right _ _ _⟩

@[simp] theorem trim_left (p q s : C.Num) :
    C.trim p (C.trim (C.pair (C.numeral 4) (C.pair p q)) s) = C.trim p s :=
  (C.trim_both p q s).1

@[simp] theorem trim_right (p q s : C.Num) :
    C.trim q (C.trim (C.pair (C.numeral 4) (C.pair p q)) s) = C.trim q s :=
  (C.trim_both p q s).2

@[simp] theorem trim_quant (i p s m : C.Num) :
    C.trim p (C.put (C.trim (C.pair (C.numeral 5) (C.pair i p)) s) i m) =
      C.trim p (C.put s i m) := by
  cases indexed with
  | false => exact C.domainRules.quantify i p s m
  | true =>
    have a := Computes.var C (fun j => if j = 3 then m else args3 i p s j)
    have q := (Computes.num C _ 5).binary ((a 0).binary (a 1) Primrec₂.natPair) Primrec₂.natPair
    have v := (q.binary (a 2) clip_pr).put (a 0) (a 3)
    exact (((a 1).binary v clip_pr).eq ((a 1).binary ((a 2).put (a 0) (a 3)) clip_pr)).valid
      fun _ => clip_quant _ _ _ _

private theorem tv_trim_binary (k : ℕ) (hk : k = 0 ∨ k = 1)
    (h : ∀ x y, vars (Nat.pair k (Nat.pair x y)) = termVars x ++ termVars y)
    (t u s : C.Num) :
    let c := C.trim (C.pair (C.numeral k) (C.pair t u)) s
    C.tv c t = C.tv s t ∧ C.tv c u = C.tv s u := by
  cases indexed with
  | false =>
    rcases hk with rfl|rfl
    · exact C.domainRules.atomicEq t u s C.zero
    · exact C.domainRules.atomicLt t u s C.zero
  | true =>
    have a := Computes.var C (args3 t u s)
    have p := (Computes.num C _ k).binary ((a 0).binary (a 1) Primrec₂.natPair) Primrec₂.natPair
    have c := p.binary (a 2) clip_pr
    have e := fun i => (c.binary (a i) termVal_pr).eq ((a 2).binary (a i) termVal_pr)
    apply ((e 0).and (e 1)).valid
    intro x
    constructor <;> apply termVal_congr <;> intro j hj <;> apply read_clip <;> simp [h, hj]

@[simp] theorem tv_trim_0 (t u s : C.Num) :
    C.tv (C.trim (C.pair (C.numeral 0) (C.pair t u)) s) t = C.tv s t :=
  (C.tv_trim_binary 0 (.inl rfl) vars_eqn t u s).1

@[simp] theorem tv_trim_0' (t u s : C.Num) :
    C.tv (C.trim (C.pair (C.numeral 0) (C.pair t u)) s) u = C.tv s u :=
  (C.tv_trim_binary 0 (.inl rfl) vars_eqn t u s).2

@[simp] theorem tv_trim_1 (t u s : C.Num) :
    C.tv (C.trim (C.pair (C.numeral 1) (C.pair t u)) s) t = C.tv s t :=
  (C.tv_trim_binary 1 (.inr rfl) vars_less t u s).1

@[simp] theorem tv_trim_1' (t u s : C.Num) :
    C.tv (C.trim (C.pair (C.numeral 1) (C.pair t u)) s) u = C.tv s u :=
  (C.tv_trim_binary 1 (.inr rfl) vars_less t u s).2

theorem tv_trim_pred (k t s : C.Num) (h : k = C.numeral 2 ∨ C.LE (C.numeral 6) k) :
    C.tv (C.trim (C.pair k t) s) t = C.tv s t := by
  cases indexed with
  | false => exact C.domainRules.predicate k t s C.zero h
  | true =>
    have a := Computes.var C (args3 k t s)
    have tag := ((a 0).eq (Computes.num C _ 2)).or ((Computes.num C _ 6).le (a 0))
    have c := ((a 0).binary (a 1) Primrec₂.natPair).binary (a 2) clip_pr
    refine (tag.imp ((c.binary (a 1) termVal_pr).eq
      ((a 2).binary (a 1) termVal_pr))).valid ?_ h
    intro x hx
    apply termVal_congr
    intro i hi
    apply read_clip
    rwa [vars_default _ _ hx]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
