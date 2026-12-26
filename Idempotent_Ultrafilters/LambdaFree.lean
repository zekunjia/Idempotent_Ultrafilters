module

public import Idempotent_Ultrafilters.LambdaFreeSemantics
public import Idempotent_Ultrafilters.LambdaForm
public import Idempotent_Ultrafilters.LambdaRename

/-!
# A free ultrafilter in the finite-type language

The formula tests zero, complement, intersection, unboundedness and
normalization on the type-one objects of the arithmetic model. The
witness itself belongs to the interpreted type-two space.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {Γ : Ctx}

def bar (x : Term Γ R) : Term Γ R :=
  .lam (.app (.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id))
    (.app x.wk (.var .zero)))

def sign (x : Term Γ R) : Term Γ R :=
  .lam (.app (.prim (Primrec.nat_min.comp Primrec.id (Primrec.const 1)))
    (.app x.wk (.var .zero)))

def cap (x y : Term Γ R) : Term Γ R :=
  .lam (.app (.app (.bin Primrec.nat_max) (.app x.wk (.var .zero)))
    (.app y.wk (.var .zero)))

theorem bar_interp (x : Term Γ R) (γ : ctx Γ) :
    (bar x).interp γ = barMap (x.interp γ) := by
  apply Ty.ext
  intro n
  change Nat.sub 1 ((x.wk (τ := N)).interp (γ,n) n) = Nat.sub 1 (x.interp γ n)
  rw [x.interp_wk (τ := N) γ n]

theorem sign_interp (x : Term Γ R) (γ : ctx Γ) :
    (sign x).interp γ = signMap (x.interp γ) := by
  apply Ty.ext
  intro n
  change Nat.min ((x.wk (τ := N)).interp (γ,n) n) 1 = Nat.min (x.interp γ n) 1
  rw [x.interp_wk (τ := N) γ n]

theorem cap_interp (x y : Term Γ R) (γ : ctx Γ) :
    (cap x y).interp γ = capMap (x.interp γ) (y.interp γ) := by
  apply Ty.ext
  intro n
  change Nat.max ((x.wk (τ := N)).interp (γ,n) n) ((y.wk (τ := N)).interp (γ,n) n) =
    Nat.max (x.interp γ n) (y.interp γ n)
  rw [x.interp_wk (τ := N) γ n,y.interp_wk (τ := N) γ n]

def mem (u : Term Γ F) (x : Term Γ R) : Form Γ := .eq (.app u x) .zero

def greater (z w : Term Γ N) : Form Γ :=
  Form.neg (.eq (.app (.app (.bin Primrec.nat_sub) z) w) .zero)

theorem greater_iff (z w : Term Γ N) (γ : ctx Γ) :
    (greater z w).holds γ ↔ Nat.lt (w.interp γ) (z.interp γ) := by
  change ¬ Nat.sub (z.interp γ) (w.interp γ) = 0 ↔ _
  exact (not_congr Nat.sub_eq_zero_iff_le).trans not_le

def free (u : Term Γ F) : Form Γ :=
  let x : Term (R::Γ) R := .var .zero
  let x' : Term (R::R::Γ) R := .var (.succ .zero)
  let x'' : Term (N::N::R::Γ) R := .var (.succ (.succ .zero))
  let y : Term (R::R::Γ) R := .var .zero
  let z : Term (N::N::R::Γ) N := .var .zero
  let w : Term (N::N::R::Γ) N := .var (.succ .zero)
  .and (.all R ((mem u.wk x).or (mem u.wk (bar x)))) <|
  .and (.all R (.all R (.imp (mem u.wk.wk (cap x' y)) (mem u.wk.wk y)))) <|
  .and (.all R (.all R (.imp (mem u.wk.wk x') (.imp (mem u.wk.wk y)
    (mem u.wk.wk (cap x' y)))))) <|
  .and (.all R (.imp (mem u.wk x) (.all N (.ex N
    (.and (greater z w) (.eq (.app x'' z) .zero)))))) <|
  .all R (.eq (.app u.wk x) (.app u.wk (sign x)))

theorem free_iff (u : Term Γ F) (γ : ctx Γ) :
    (free u).holds γ ↔ arithmetic.FreeUF (asFunctional (u.interp γ)) := by
  rw [← freeMap_iff]
  let a : Term (R::Γ) R := .var .zero
  let b : Term (R::R::Γ) R := .var (.succ .zero)
  let c : Term (R::R::Γ) R := .var .zero
  let u₁ : Term (R::Γ) F := u.wk
  let u₂ : Term (R::R::Γ) F := u₁.wk
  have hu (x : R.den) : u₁.interp (γ,x) = u.interp γ := u.interp_wk (τ := R) γ x
  have hv (x y : R.den) : u₂.interp ((γ,x),y) = u.interp γ :=
    (u₁.interp_wk (τ := R) (γ,x) y).trans (hu x)
  simp only [free,Form.holds,FreeMap]
  apply and_congr
  · apply forall_congr'
    intro x
    apply (Form.holds_or (mem u₁ a) (mem u₁ (bar a)) (γ,x)).trans
    change (u₁.interp (γ,x) x = 0 ∨ u₁.interp (γ,x) ((bar a).interp (γ,x)) = 0) ↔ _
    rw [hu x,bar_interp a (γ,x)]
    exact Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    change (u₂.interp ((γ,x),y) ((cap b c).interp ((γ,x),y)) = 0 →
      u₂.interp ((γ,x),y) y = 0) ↔ _
    rw [hv x y,cap_interp b c ((γ,x),y)]
    exact Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    change (u₂.interp ((γ,x),y) x = 0 → u₂.interp ((γ,x),y) y = 0 →
      u₂.interp ((γ,x),y) ((cap b c).interp ((γ,x),y)) = 0) ↔ _
    rw [hv x y,cap_interp b c ((γ,x),y)]
    exact Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro x
    apply imp_congr
    · change u₁.interp (γ,x) x = 0 ↔ _
      rw [hu x]
    apply forall_congr'
    intro n
    apply exists_congr
    intro i
    exact and_congr (greater_iff _ _ _) Iff.rfl
  · apply forall_congr'
    intro x
    change u₁.interp (γ,x) x = u₁.interp (γ,x) ((sign a).interp (γ,x)) ↔ _
    rw [hu x,sign_interp a (γ,x)]
    exact Iff.rfl

theorem has_free : ∃ u : F.den, (free (Γ := [F]) (.var .zero)).holds ((),u) := by
  obtain ⟨U,hU⟩ := free_functional
  exact ⟨U,(free_iff _ _).mpr hU⟩

end Idempotent_Ultrafilters.Higher.Lambda
