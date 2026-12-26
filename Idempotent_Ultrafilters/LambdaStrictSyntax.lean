module

public import Idempotent_Ultrafilters.LambdaLowProof

/-! # Numerical recursion with two forms of abstraction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def Arg (t : Ty) := t = N ∨ t = R

theorem Arg.small (h : Arg σ) : Small σ := h.imp_right Or.inl

theorem Arg.arrow (h : Arg σ) : Small (σ ⇒ₜ N) := by
  rcases h with rfl|rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

def loop (a : Term Γ N) (b : Term (N :: N :: Γ) N) (n : Term Γ N) :=
  Term.recursor a b.lam.lam n

/-- Purely three-sort term congruence. The two bound variables of a loop
are the preceding result and the index. No combinator or primitive symbol,
and no higher-type equality or application, is a formation rule. -/
inductive Conv : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Term Γ σ → Prop where
  | var {Γ : Ctx} {σ : Ty} (s : Small σ) (v : Var Γ σ) : Conv (.var v) (.var v)
  | zero {Γ : Ctx} : Conv (Γ := Γ) .zero .zero
  | succ {Γ : Ctx} {x y : Term Γ N} : Conv x y → Conv x.succ y.succ
  | app {Γ : Ctx} {σ : Ty} (s : Arg σ) {f g : Term Γ (σ ⇒ₜ N)} {x y : Term Γ σ} :
      Conv f g → Conv x y → Conv (.app f x) (.app g y)
  | lam {Γ : Ctx} {σ : Ty} (s : Arg σ) {x y : Term (σ :: Γ) N} : Conv x y → Conv x.lam y.lam
  | recur {Γ : Ctx} {a a' i i' : Term Γ N} {b b' : Term (N :: N :: Γ) N} :
      Conv a a' → Conv b b' → Conv i i' → Conv (loop a b i) (loop a' b' i')
  | beta {Γ : Ctx} {σ : Ty} (s : Arg σ) {b : Term (σ :: Γ) N} {x : Term Γ σ} :
      Conv b b → Conv x x → Conv (b.lam.app x) (b.inst x)
  | eta {Γ : Ctx} {σ : Ty} (s : Arg σ) {f : Term Γ (σ ⇒ₜ N)} :
      Conv f f → Conv ((f.wk.app (.var .zero)).lam) f
  | start {Γ : Ctx} {a : Term Γ N} {b : Term (N :: N :: Γ) N} :
      Conv a a → Conv b b → Conv (loop a b .zero) a
  | step {Γ : Ctx} {a i : Term Γ N} {b : Term (N :: N :: Γ) N} :
      Conv a a → Conv b b → Conv i i →
        Conv (loop a b i.succ) ((b.inst (loop a b i).wk).inst i)
  | symm {Γ : Ctx} {σ : Ty} {x y : Term Γ σ} : Conv x y → Conv y x
  | trans {Γ : Ctx} {σ : Ty} {x y z : Term Γ σ} : Conv x y → Conv y z → Conv x z
  | subst {Γ Δ : Ctx} {σ : Ty} {x y : Term Γ σ} {r t : Subst Γ Δ} :
      Conv x y → (∀ {τ} (v : Var Γ τ), Small τ → Conv (r v) (t v)) →
        Conv (x.subst r) (y.subst t)

abbrev Fit (x : Term Γ σ) := Conv x x

theorem Conv.left {x y : Term Γ σ} (a : Conv x y) : Fit x := a.trans a.symm
theorem Conv.right {x y : Term Γ σ} (a : Conv x y) : Fit y := a.symm.trans a

def Map (r : Subst Γ Δ) := ∀ {τ} (v : Var Γ τ), Small τ → Fit (r v)

theorem Conv.wk {x y : Term Γ σ} (h : Conv x y) : Conv (x.wk (τ := τ)) y.wk := by
  rw [Term.wk_eq_subst,Term.wk_eq_subst]
  exact h.subst (fun _ s => .var s _)

theorem Map.lift {r : Subst Γ Δ} (h : Map r) : Map (Subst.lift (τ := τ) r) := by
  intro σ v s
  cases v with
  | zero => exact .var s _
  | succ v => exact (h v s).wk

theorem Map.single {x : Term Γ σ} (h : Fit x) : Map (Subst.single x) := by
  intro τ v s
  cases v with
  | zero => exact h
  | succ v => exact .var s _

theorem Map.id : Map (Γ := Γ) Term.var := fun v s => .var s v

end Idempotent_Ultrafilters.Higher.Lambda.Strict
