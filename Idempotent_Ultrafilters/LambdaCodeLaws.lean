module

public import Idempotent_Ultrafilters.LambdaCompile
public import Idempotent_Ultrafilters.LambdaRules
public import Idempotent_Ultrafilters.LambdaNumber

/-!
# Deriving the propositional laws of the numerical translation

The selector converts conditional numerical identities into unconditional
equations, followed by congruence. The only induction used here is the
quantifier-free derivation of positivity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Compile

open Search

variable {Γ : Ctx} {H : List (Form Γ)}

private theorem atZero (p q r : Pure) (h : ∀ x, p.val x = 0 → q.val x = r.val x)
    (s : ℕ → Term Γ N) (hp : Proves H (.eq (p.fill s) .zero)) :
    Proves H (.eq (q.fill s) (r.fill s)) := by
  have d := (pick_arg hp (q.fill s) (r.fill s)).trans (pick_zero _ _)
  refine d.sym.trans (pure (ppick p q r) r ?_ s)
  intro x
  rw [eval_pick]
  split
  · exact h x ‹_›
  · rfl

private theorem atZeros (p q r : Pure)
    (h : ∀ x, p.val x = 0 → q.val x = 0 → r.val x = 0)
    (s : ℕ → Term Γ N) (hp : Proves H (.eq (p.fill s) .zero))
    (hq : Proves H (.eq (q.fill s) .zero)) : Proves H (.eq (r.fill s) .zero) := by
  have d := (pick_arg hq (r.fill s) .zero).trans (pick_zero _ _)
  refine d.sym.trans (atZero p (ppick q r .zero) .zero ?_ s hp)
  intro x hx
  rw [eval_pick]
  split
  · exact h x hx ‹_›
  · rfl

private def peq (a b : Pure) : Pure :=
  .bin (Primrec.ite (Primrec.eq (α := ℕ)) (Primrec.const (0 : ℕ))
    (Primrec.const 1)).to₂ a b

private def pnot (a : Pure) : Pure :=
  .prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) a

private def pmax (a b : Pure) : Pure := .bin Primrec.nat_max a b

theorem eqLaw (a b : Term Γ N) :
    Proves H ((Form.eq (eqCode a b) .zero).iff (.eq a b)) := by
  refine .conj (.intro ?_) (.intro ?_)
  · refine atZero (peq (.var 0) (.var 1)) (.var 0) (.var 1) ?_
      (fun i => if i = 0 then a else b) first
    intro x
    change (if x 0 = x 1 then (0 : ℕ) else 1) = 0 → x 0 = x 1
    simp
  · have d : Proves (Form.eq a b :: H) (.eq b a) := Proof.sym first
    refine (d.arg (.app (.bin (Primrec.ite (Primrec.eq (α := ℕ))
      (Primrec.const (0 : ℕ)) (Primrec.const 1)).to₂) a)).trans ?_
    refine pure (peq (.var 0) (.var 0)) .zero ?_ (fun _ => a)
    intro x
    change (if x 0 = x 0 then (0 : ℕ) else 1) = 0
    simp

theorem notLaw (a : Term Γ N) :
    Proves H ((Form.eq (notCode a) .zero).iff (Form.eq a .zero).neg) := by
  refine .conj (.intro (.intro ?_)) (.intro ?_)
  · apply Proof.mp one_ne_zero
    refine atZeros (pnot (.var 0)) (.var 0) (.succ .zero) ?_ (fun _ => a)
      (Proof.add first) first
    intro x
    change 1 - x 0 = 0 → x 0 = 0 → 1 = 0
    omega
  · have d : Proves ((Form.eq a .zero).neg :: H) (.eq (imin a one) one) :=
      positive first
    have e := (pick_arg d .zero (notCode a)).trans (pick_one _ _)
    refine e.sym.trans (pure (ppick (pmin (.var 0) (.succ .zero)) .zero
      (pnot (.var 0))) .zero ?_ (fun _ => a))
    intro x
    rw [eval_pick]
    change (if min (x 0) 1 = 0 then 0 else 1 - x 0) = 0
    split <;> omega

theorem impLaw (a b : Term Γ N) :
    Proves H ((Form.eq (impCode a b) .zero).iff (.imp (.eq a .zero) (.eq b .zero))) := by
  refine .conj (.intro (.intro ?_)) (.intro ?_)
  · refine atZeros (pmin (pnot (.var 0)) (.var 1)) (.var 0) (.var 1) ?_
      (fun i => if i = 0 then a else b) (Proof.add first) first
    intro x
    change min (1 - x 0) (x 1) = 0 → x 0 = 0 → x 1 = 0
    omega
  · apply Lambda.split (.eq a .zero)
    · refine atZero (.var 1) (pmin (pnot (.var 0)) (.var 1)) .zero ?_
        (fun i => if i = 0 then a else b) (.mp (Proof.add first) first)
      intro x
      change x 1 = 0 → min (1 - x 0) (x 1) = 0
      omega
    · refine atZero (pnot (.var 0)) (pmin (pnot (.var 0)) (.var 1)) .zero ?_
        (fun i => if i = 0 then a else b) (.mp (Proof.right (notLaw a)) first)
      intro x
      change 1 - x 0 = 0 → min (1 - x 0) (x 1) = 0
      omega

theorem andLaw (a b : Term Γ N) :
    Proves H ((Form.eq (andCode a b) .zero).iff (.and (.eq a .zero) (.eq b .zero))) := by
  refine .conj (.intro (.conj ?_ ?_)) (.intro ?_)
  · refine atZero (pmax (.var 0) (.var 1)) (.var 0) .zero ?_
      (fun i => if i = 0 then a else b) first
    intro x
    change max (x 0) (x 1) = 0 → x 0 = 0
    omega
  · refine atZero (pmax (.var 0) (.var 1)) (.var 1) .zero ?_
      (fun i => if i = 0 then a else b) first
    intro x
    change max (x 0) (x 1) = 0 → x 1 = 0
    omega
  · refine atZeros (.var 0) (.var 1) (pmax (.var 0) (.var 1)) ?_
      (fun i => if i = 0 then a else b) (.left first) (.right first)
    intro x
    change x 0 = 0 → x 1 = 0 → max (x 0) (x 1) = 0
    omega

end Idempotent_Ultrafilters.Higher.Lambda.Compile
