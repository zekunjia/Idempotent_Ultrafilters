module

public import Idempotent_Ultrafilters.LambdaRules
public import Idempotent_Ultrafilters.LambdaFree

/-!
# Numerical deductions used in bounded search

All arithmetic reasoning below is on pure numerical identities.
An inequality is represented by the negation of a numerical equation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Search

variable {Γ : Ctx} {H : List (Form Γ)}

def isZero (x : Term Γ N) : Form Γ := .eq x .zero
def one : Term Γ N := .succ .zero

def mn : Term Γ (N ⇒ₜ R) := .bin Primrec.nat_min
def sub : Term Γ (N ⇒ₜ R) := .bin Primrec.nat_sub

def imin (x y : Term Γ N) := (mn.app x).app y
def diff (x y : Term Γ N) := (sub.app x).app y

def pmin (x y : Pure) : Pure := .bin Primrec.nat_min x y
def pdiff (x y : Pure) : Pure := .bin Primrec.nat_sub x y

theorem pure (p q : Pure) (h : ∀ a, p.val a = q.val a) (s : ℕ → Term Γ N) :
    Proves H (.eq (p.fill s) (q.fill s)) :=
  Proof.defining (.arithmetic p q (PrimEquation.complete h) s)

theorem min_zero (x : Term Γ N) : Proves H (.eq (imin x .zero) .zero) :=
  pure (pmin (.var 0) .zero) .zero
    (fun a => show min (a 0) 0 = 0 by omega) (fun _ => x)

theorem zero_min (x : Term Γ N) : Proves H (.eq (imin .zero x) .zero) :=
  pure (pmin .zero (.var 0)) .zero
    (fun a => show min 0 (a 0) = 0 by omega) (fun _ => x)

theorem zero_diff (x : Term Γ N) : Proves H (.eq (diff .zero x) .zero) :=
  pure (pdiff .zero (.var 0)) .zero
    (fun a => show 0 - a 0 = 0 by omega) (fun _ => x)

theorem one_ne_zero : Proves H (isZero one).neg := .nonzero .zero

theorem positive {x : Term Γ N} (hp : Proves H (isZero x).neg) :
    Proves H (.eq (imin x one) one) := by
  let k : Term (N::Γ) N := .var .zero
  let p : Form (N::Γ) := .imp (isZero k).neg (.eq (imin k one) one)
  have ind : Proves H (.all N p) := by
    apply Proof.induction p (.inr (.imp (.imp (.eq _ _) .bot) (.eq _ _)))
    · apply Proof.intro
      exact explode (.mp first (Proof.eqRefl .zero))
    · apply Proof.intro
      exact pure (pmin (.succ (.var 0)) (.succ .zero)) (.succ .zero)
        (fun a => show min (a 0 + 1) 1 = 1 by omega) (fun _ => k)
  exact .mp (.spec x ind) hp

def pickValue (z i : ℕ) : ℕ := if i = 0 then z.unpair.1 else z.unpair.2

theorem pickPrim : Primrec₂ pickValue :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))

def pick (a b c : Term Γ N) : Term Γ N :=
  .app (.app (.bin pickPrim) (.app (.app (.bin Primrec₂.natPair) b) c)) a

def ppick (a b c : Pure) : Pure :=
  .bin pickPrim (.bin Primrec₂.natPair b c) a

theorem eval_pick (a b c : Pure) (x : ℕ → ℕ) :
    (ppick a b c).val x = if a.val x = 0 then b.val x else c.val x := by
  change pickValue (Nat.pair (b.val x) (c.val x)) (a.val x) = _
  simp only [pickValue,Nat.unpair_pair]

theorem pick_zero (x y : Term Γ N) : Proves H (.eq (pick .zero x y) x) :=
  pure (ppick .zero (.var 0) (.var 1)) (.var 0)
    (fun _ => by rw [eval_pick]; rfl) (fun i => if i = 0 then x else y)

theorem pick_one (x y : Term Γ N) : Proves H (.eq (pick one x y) y) :=
  pure (ppick (.succ .zero) (.var 0) (.var 1)) (.var 1)
    (fun _ => by rw [eval_pick]; rfl) (fun i => if i = 0 then x else y)

theorem pick_arg {a b : Term Γ N} (h : Proves H (.eq a b)) (x y : Term Γ N) :
    Proves H (.eq (pick a x y) (pick b x y)) :=
  h.arg (.app (.bin pickPrim) (.app (.app (.bin Primrec₂.natPair) x) y))

theorem boundary {n i : Term Γ N} (h : Proves H (isZero (diff n i)))
    (g : Proves H (isZero (diff n.succ i)).neg) : Proves H (.eq n i) := by
  let a := pdiff (.var 0) (.var 1)
  let b := pmin (pdiff (.succ (.var 0)) (.var 1)) (.succ .zero)
  let v := imin (diff n.succ i) one
  have he : Proves H (.eq (pick (diff n i) (pick v i n) i) i) := by
    refine pure (ppick a (ppick b (.var 1) (.var 0)) (.var 1)) (.var 1) ?_
      (fun j => if j = 0 then n else i)
    intro x
    rw [eval_pick,eval_pick]
    change (if x 0 - x 1 = 0 then
      (if min (x 0+1-x 1) 1 = 0 then x 1 else x 0) else x 1) = x 1
    split_ifs <;> omega
  have h₁ := (pick_arg h (pick v i n) i).trans (pick_zero _ _)
  have h₂ := (pick_arg (positive g) i n).trans (pick_one _ _)
  exact (h₁.trans h₂).sym.trans he

end Idempotent_Ultrafilters.Higher.Lambda.Search
