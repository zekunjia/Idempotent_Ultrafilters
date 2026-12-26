module

public import Idempotent_Ultrafilters.LambdaBareFilterBase

/-!
# A recursion-only filter law with explicit intersection

The intersection of two zero sets is the zero set of pointwise addition.
Double complementation normalizes a real to its binary indicator. In
particular neither operation requires a primitive-recursive symbol.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.CoreSearch

variable {Γ : Ctx}

def meet (x y : Term Γ R) : Term Γ R :=
  .lam (add (x.wk.app (.var .zero)) (y.wk.app (.var .zero)))

def freeness (u : Var Γ F) : Form Γ :=
  let x : Term (R::R::Γ) R := .var (.succ .zero)
  let y : Term (R::R::Γ) R := .var .zero
  let w : Term (R::Γ) R := .var .zero
  let U : Term (R::Γ) F := .var (.succ u)
  .and (requirements u) <|
  .and (.all R (.all R (.imp (mem U.wk (meet x y)) (mem U.wk y)))) <|
  .and (.all R (.all R (.imp (mem U.wk x) (.imp (mem U.wk y)
    (mem U.wk (meet x y)))))) <|
  .all R (.eq (U.app w) (U.app (opposite (opposite w))))

theorem freeness_unindexed (u : Var Γ F) : (freeness u).Unindexed := by
  refine ⟨requirements_unindexed u,?_⟩
  simp only [mem,meet,opposite,flip,stop,add,inc,Search.one,Term.wk,Term.rename,
    Form.Unindexed,Term.Unindexed,true_and]

theorem meet_interp (x y : Term Γ R) (γ : ctx Γ) (n : N.den) :
    (meet x y).interp γ n = Nat.add (x.interp γ n) (y.interp γ n) := by
  refine (add_interp (x.wk.app (.var .zero)) (y.wk.app (.var .zero)) (γ,n)).trans ?_
  exact congrArg₂ (fun a b : R.den => Nat.add (a n) (b n))
    (x.interp_wk (τ := N) γ n) (y.interp_wk (τ := N) γ n)

theorem double_interp (x : Term Γ R) (γ : ctx Γ) :
    (opposite (opposite x)).interp γ = signMap (x.interp γ) := by
  rw [opposite_interp,bar_interp,opposite_interp,bar_interp]
  apply Ty.ext
  intro i
  exact (show ∀ n : ℕ, 1 - (1 - n) = min n 1 by intro n; omega) (x.interp γ i)

theorem normalized_meet (x y : Term Γ R) (γ : ctx Γ) :
    signMap ((meet x y).interp γ) = signMap (capMap (x.interp γ) (y.interp γ)) := by
  apply Ty.ext
  intro i
  exact (congrArg (fun j : ℕ => min j 1) (meet_interp x y γ i)).trans
    ((show ∀ a b : ℕ, min (a+b) 1 = min (max a b) 1 by intros; omega)
      (x.interp γ i) (y.interp γ i))

theorem freeness_iff (u : F.den) :
    (freeness (Γ := [F]) .zero).holds ((),u) ↔ (free (Γ := [F]) (.var .zero)).holds ((),u) := by
  refine Iff.trans (b := FreeMap u) ?_ ((freeMap_iff u).trans
    (free_iff (Γ := [F]) (.var .zero) ((),u)).symm)
  let a : Term [R,R,F] R := .var (.succ .zero)
  let b : Term [R,R,F] R := .var .zero
  let w : Term [R,F] R := .var .zero
  let z (x y : R.den) := (meet a b).interp ((((),u),x),y)
  have norm (x : R.den) : (opposite (opposite w)).interp (((),u),x) = signMap x :=
    double_interp w _
  have eq (hn : ∀ x : R.den, u x = u (signMap x)) (x y : R.den) :
      u (z x y) = u (capMap x y) :=
    (hn _).trans ((congrArg (fun t : R.den => u t) (normalized_meet a b ((((),u),x),y))).trans
      (hn _).symm)
  change ((requirements (Γ := [F]) .zero).holds ((),u) ∧
    (∀ x y : R.den, u (z x y) = 0 → u y = 0) ∧
    (∀ x y : R.den, u x = 0 → u y = 0 → u (z x y) = 0) ∧
    ∀ x : R.den, u x = u ((opposite (opposite w)).interp (((),u),x))) ↔ _
  simp only [norm,requirements_iff,Search.clauses_iff]
  constructor
  · rintro ⟨⟨a,d⟩,b,c,e⟩
    exact ⟨a,fun x y hx => b x y ((eq e x y).trans hx),
      fun x y hx hy => (eq e x y).symm.trans (c x y hx hy),d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨a,d⟩,fun x y hx => b x y ((eq e x y).symm.trans hx),
      fun x y hx hy => (eq e x y).trans (c x y hx hy),e⟩

end Idempotent_Ultrafilters.Higher.Lambda.CoreSearch
