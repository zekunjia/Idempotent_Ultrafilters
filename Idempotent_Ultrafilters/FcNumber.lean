module

public import Idempotent_Ultrafilters.FcRules

/-!
# Numerical deductions used in bounded search

All arithmetic reasoning below is on pure numerical identities.
An inequality is represented by the negation of a numerical equation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Search

open Ty Term

variable {Γ : Ctx} {H : List (Form Γ)}

def zero : Term Γ N := .num 0
def one : Term Γ N := .num 1

def mn := @bin Γ min Primrec.nat_min
def sub := @bin Γ Nat.sub Primrec.nat_sub

def imin (x y : Term Γ N) := mn.two x y
def diff (x y : Term Γ N) := sub.two x y

def pureBin (f : ℕ → ℕ → ℕ) (h : Primrec₂ f) (x y : Pure 0) : Pure 0 :=
  .app 0 (.app 1 (.prim 1 (Function.uncurry f) h) x) y

def pmin := pureBin min Primrec.nat_min
def pdiff := pureBin Nat.sub Primrec.nat_sub
def psucc (x : Pure 0) : Pure 0 := .app 0 (.prim 0 Nat.succ Primrec.succ) x

theorem pure (p q : Pure 0) (h : ∀ a, p.val a = q.val a) (s : ℕ → Term Γ N) :
    Proves H (.eq (p.fill s) (q.fill s)) := .defining (.arithmetic p q (Pure.derive h) s)

theorem min_zero (x : Term Γ N) : Proves H (.eq (imin x zero) zero) :=
  pure (pmin (.var 0) (.num 0)) (.num 0)
    (fun a => show min (a 0) 0 = 0 by omega) (fun _ => x)

theorem zero_min (x : Term Γ N) : Proves H (.eq (imin zero x) zero) :=
  pure (pmin (.num 0) (.var 0)) (.num 0)
    (fun a => show min 0 (a 0) = 0 by omega) (fun _ => x)

theorem zero_diff (x : Term Γ N) : Proves H (.eq (diff zero x) zero) :=
  pure (pdiff (.num 0) (.var 0)) (.num 0)
    (fun a => show 0 - a 0 = 0 by omega) (fun _ => x)

theorem one_ne_zero {rules : ArithmeticRules} :
    Proof false H (isZero one).neg rules := by
  have h : Proof false (isZero one::H) (.eq (succ zero) one) rules :=
    .defining (.numeral 0)
  exact .intro (.mp (.nonzero _) (h.trans first))

theorem positive {x : Term Γ N} (hp : Proves H (isZero x).neg) :
    Proves H (.eq (imin x one) one) := by
  let k : Term (N::Γ) N := .var .here
  let p : Form (N::Γ) := .imp (isZero k).neg (.eq (imin k one) one)
  have ind : Proves H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
    · apply Proof.intro
      exact explode (.mp first (.refl zero))
    · apply Proof.intro
      exact pure (pmin (psucc (.var 0)) (.num 1)) (.num 1)
        (fun a => show min (a 0 + 1) 1 = 1 by omega) (fun _ => k)
  exact .mp (.spec x ind) hp

def pickValue (z : ℕ × ℕ × ℕ) : ℕ := if z.1 = 0 then z.2.1 else z.2.2

theorem pickPrim : Primrec pickValue :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

def select : Term Γ (low 3) := .prim 2 pickValue pickPrim

def pick (a b c : Term Γ N) := (app 0 (low 2) select a).two b c

def ppick (a b c : Pure 0) : Pure 0 :=
  .app 0 (.app 1 (.app 2 (.prim 2 pickValue pickPrim) a) b) c

theorem pick_zero (x y : Term Γ N) : Proves H (.eq (pick zero x y) x) :=
  pure (ppick (.num 0) (.var 0) (.var 1)) (.var 0) (fun _ => rfl)
    (fun i => if i = 0 then x else y)

theorem pick_one (x y : Term Γ N) : Proves H (.eq (pick one x y) y) :=
  pure (ppick (.num 1) (.var 0) (.var 1)) (.var 1) (fun _ => rfl)
    (fun i => if i = 0 then x else y)

theorem pick_arg {a b : Term Γ N} (h : Proves H (.eq a b)) (x y : Term Γ N) :
    Proves H (.eq (pick a x y) (pick b x y)) :=
  ((h.arg (n := 0) (t := low 2) select).fn (n := 0) (t := R) x).fn (n := 0) (t := N) y

theorem boundary {n i : Term Γ N} (h : Proves H (isZero (diff n i)))
    (g : Proves H (isZero (diff n.succ i)).neg) : Proves H (.eq n i) := by
  let a := pdiff (.var 0) (.var 1)
  let b := pmin (pdiff (psucc (.var 0)) (.var 1)) (.num 1)
  let v := imin (diff n.succ i) one
  have he : Proves H (.eq (pick (diff n i) (pick v i n) i) i) := by
    refine pure (ppick a (ppick b (.var 1) (.var 0)) (.var 1)) (.var 1) ?_
      (fun j => if j = 0 then n else i)
    intro x
    change (if x 0 - x 1 = 0 then
      (if min (x 0+1-x 1) 1 = 0 then x 1 else x 0) else x 1) = x 1
    split_ifs <;> omega
  have h₁ := (pick_arg h (pick v i n) i).trans (pick_zero _ _)
  have h₂ := (pick_arg (positive g) i n).trans (pick_one _ _)
  exact (h₁.trans h₂).sym.trans he

end Idempotent_Ultrafilters.Higher.Fc.Search
