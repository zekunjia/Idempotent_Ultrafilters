module

public import Idempotent_Ultrafilters.LambdaBracket
public import Idempotent_Ultrafilters.LambdaTransport

/-!
# Scalar normal forms for typed numerical expressions

Only variables of the three low sorts may occur as heads in a scalar
expression. In particular an argument to a functional is given as the
abstraction of another scalar expression. To handle higher types inside
a term, reducibility at an arrow tests application after any renaming.
The proof treats indexed functions as opaque constants and does not use
their arithmetic equations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

def Small (σ : Ty) : Prop := σ = N ∨ σ = R ∨ σ = F

inductive Scalar : {Γ : Ctx} → Term Γ N → Prop
  | var {Γ : Ctx} (v : Var Γ N) : Scalar (.var v)
  | zero {Γ : Ctx} : Scalar (.zero (Γ := Γ))
  | succ {Γ : Ctx} {t : Term Γ N} : Scalar t → Scalar t.succ
  | prim {Γ : Ctx} {f : ℕ → ℕ} (hf : Primrec f) {t : Term Γ N} :
      Scalar t → Scalar (.app (.prim hf) t)
  | bin {Γ : Ctx} {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) {t u : Term Γ N} :
      Scalar t → Scalar u → Scalar (.app (.app (.bin hf) t) u)
  | read {Γ : Ctx} (v : Var Γ R) {t : Term Γ N} : Scalar t → Scalar (.app (.var v) t)
  | oracle {Γ : Ctx} (v : Var Γ F) {t : Term (N :: Γ) N} :
      Scalar t → Scalar (.app (.var v) (.lam t))
  | recursor {Γ : Ctx} {a n : Term Γ N} {b : Term (N :: N :: Γ) N} :
      Scalar a → Scalar b → Scalar n → Scalar (.recursor a (.lam (.lam b)) n)

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

theorem Scalar.rename {t : Term Γ N} (h : Scalar t) (ρ : Ren Γ Δ) :
    Scalar (t.rename ρ) := by
  induction h generalizing Δ with
  | var v => exact .var (ρ v)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih ρ)
  | prim g _ ih => exact .prim g (ih ρ)
  | bin g _ _ ih jh => exact .bin g (ih ρ) (jh ρ)
  | read v _ ih => exact .read (ρ v) (ih ρ)
  | oracle v _ ih => exact .oracle (ρ v) (ih (Ren.lift ρ))
  | recursor _ _ _ ih jh kh => exact .recursor (ih ρ) (jh (Ren.lift (Ren.lift ρ))) (kh ρ)

theorem Term.rename_eq_subst (t : Term Γ σ) (ρ : Ren Γ Δ) :
    t.rename ρ = t.subst (fun v => .var (ρ v)) := by
  rw [← t.rename_subst ρ Term.var,Term.subst_id]

variable {rules : ArithmeticRules}

theorem Proof.rename_equal {a b : Term Γ σ} (h : Proof false [] (Equal σ a b) rules) (ρ : Ren Γ Δ) :
    Proof false [] (Equal σ (a.rename ρ) (b.rename ρ)) rules := by
  rw [Term.rename_eq_subst,Term.rename_eq_subst,← Equal.subst]
  exact h.subst _

def Reducible (rules : ArithmeticRules) : (σ : Ty) → {Γ : Ctx} → Term Γ σ → Prop
  | .N, _, t => ∃ s, Scalar s ∧ Proof false [] (Equal N s t) rules
  | .arr σ τ, Γ, f => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Term Δ σ),
      Reducible rules σ x → Reducible rules τ ((f.rename ρ).app x)

namespace Reducible

theorem rewrite {a b : Term Γ σ} (ha : Reducible rules σ a)
    (e : Proof false [] (Equal σ a b) rules) :
    Reducible rules σ b := by
  induction σ generalizing Γ with
  | N =>
    obtain ⟨t,h,d⟩ := ha
    exact ⟨t,h,d.extTrans e⟩
  | arr σ τ _ ih =>
    intro Δ ρ x hx
    exact ih (ha ρ x hx) ((e.rename_equal ρ).fn x)

theorem rename {a : Term Γ σ} (ha : Reducible rules σ a) (ρ : Ren Γ Δ) :
    Reducible rules σ (a.rename ρ) := by
  cases σ with
  | N =>
    obtain ⟨t,h,d⟩ := ha
    exact ⟨_,h.rename ρ,d.rename_equal ρ⟩
  | arr σ τ =>
    intro Θ θ x hx
    rw [Term.rename_rename]
    exact ha _ x hx

theorem app {f : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ}
    (hf : Reducible rules (σ ⇒ₜ τ) f) (hx : Reducible rules σ x) :
    Reducible rules τ (f.app x) := by
  have h := hf (fun v => v) x hx
  rwa [Term.rename_eq_subst,Term.subst_id] at h

theorem fresh {f : Term Γ (N ⇒ₜ τ)} (hf : Reducible rules (N ⇒ₜ τ) f) :
    Reducible rules τ (f.wk.app (.var .zero)) :=
  hf Var.succ _ ⟨_,.var .zero,.refl _⟩

theorem real {f : Term Γ R} (hf : Reducible rules R f) :
    ∃ t : Term (N :: Γ) N, Scalar t ∧ Proof false [] (Equal R t.lam f) rules := by
  obtain ⟨t,h,d⟩ := hf.fresh
  refine ⟨t,h,?_⟩
  rw [Equal]
  exact .gen (t.beta_newest.extTrans d)

theorem step {f : Term Γ (N ⇒ₜ R)} (hf : Reducible rules (N ⇒ₜ R) f) :
    ∃ t : Term (N :: N :: Γ) N, Scalar t ∧ Proof false [] (Equal (N ⇒ₜ R) t.lam.lam f) rules := by
  obtain ⟨t,h,d⟩ := real (fresh hf)
  refine ⟨t,h,?_⟩
  rw [Equal]
  exact .gen (t.lam.beta_newest.extTrans d)

theorem variable_of_small (v : Var Γ σ) (h : Small σ) : Reducible rules σ (.var v) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.var v,.refl _⟩
  · intro Δ ρ x hx
    obtain ⟨s,hs,d⟩ := hx
    exact ⟨_,.read (ρ v) hs,d.extArg _⟩
  · intro Δ ρ x hx
    obtain ⟨s,hs,d⟩ := hx.real
    exact ⟨_,.oracle (ρ v) hs,d.extArg _⟩

private theorem successor {a : Term Γ N} (ha : Reducible rules N a) : Reducible rules N a.succ := by
  obtain ⟨s,hs,d⟩ := ha
  have β (x : Term Γ N) : Proof false [] (Equal N (Term.suc.app x) x.succ) rules :=
    .defining (.beta (.succ (.var .zero)) x)
  exact ⟨_,.succ hs,((β s).extSym.extTrans (d.extArg Term.suc)).extTrans (β a)⟩

private theorem recur {a n : Term Γ N} {f : Term Γ (N ⇒ₜ R)}
    (ha : Reducible rules N a) (hf : Reducible rules (N ⇒ₜ R) f) (hn : Reducible rules N n) :
    Reducible rules N (.recursor a f n) := by
  obtain ⟨s,hs,ds⟩ := ha
  obtain ⟨t,ht,dt⟩ := step hf
  obtain ⟨u,hu,du⟩ := hn
  have d₁ := ((ds.extArg Term.recConst).fn t.lam.lam).extTrans (dt.extArg (Term.recConst.app a))
  have d₂ := (d₁.fn u).extTrans (du.extArg ((Term.recConst.app a).app f))
  exact ⟨_,.recursor hs ht hu,((Term.recConst_apply s t.lam.lam u).extSym.extTrans d₂).extTrans
    (Term.recConst_apply a f n)⟩

theorem fundamental (t : Term Γ σ) (ρ : Subst Γ Δ)
    (hρ : ∀ {υ : Ty} (v : Var Γ υ), Reducible rules υ (ρ v)) :
    Reducible rules σ (t.subst ρ) := by
  induction t generalizing Δ with
  | var v => exact hρ v
  | app _ _ ih jh => exact app (ih ρ hρ) (jh ρ hρ)
  | zero => exact ⟨_,.zero,.refl _⟩
  | succ _ ih => exact successor (ih ρ hρ)
  | recursor _ _ _ ih jh kh => exact recur (ih ρ hρ) (jh ρ hρ) (kh ρ hρ)
  | prim g =>
    intro Θ θ x hx
    obtain ⟨s,hs,d⟩ := hx
    exact ⟨_,.prim g hs,d.extArg (.prim g)⟩
  | bin g =>
    intro Θ θ x hx Ξ ξ y hy
    obtain ⟨s,hs,d⟩ := rename hx ξ
    obtain ⟨u,hu,e⟩ := hy
    exact ⟨_,.bin g hs hu,((d.extArg (.bin g)).fn u).extTrans (e.extArg _)⟩
  | @lam Γ σ τ b ih =>
    intro Θ θ x hx
    let a := (b.subst (Subst.lift ρ)).rename (Ren.lift θ)
    have β : Proof false [] (Equal τ (a.lam.app x) (a.inst x)) rules := .defining (.beta a x)
    refine rewrite ?_ β.extSym
    unfold a
    rw [Term.inst,Term.rename_subst,Term.subst_subst]
    apply ih
    intro υ v
    cases v with
    | zero => exact hx
    | succ v =>
      change Reducible rules _ ((ρ v).wk.subst (fun w => Subst.single x (Ren.lift θ w)))
      rw [Term.wk,Term.rename_subst]
      have d := rename (hρ v) θ
      rwa [Term.rename_eq_subst] at d

end Reducible

theorem Var.in_context (v : Var Γ σ) : σ ∈ Γ := by
  induction v with
  | zero => exact List.mem_cons_self ..
  | succ _ ih => exact List.mem_cons_of_mem _ ih

theorem Term.reducible (t : Term Γ σ) (h : ∀ υ ∈ Γ, Small υ) : Reducible rules σ t := by
  simpa only [Term.subst_id] using Reducible.fundamental (rules := rules) t Term.var
    (fun v => Reducible.variable_of_small v (h _ v.in_context))

theorem Term.scalar (t : Term Γ N) (h : ∀ σ ∈ Γ, Small σ) :
    ∃ s : Term Γ N, Scalar s ∧ Proof false [] (Equal N s t) rules :=
  t.reducible h

end Idempotent_Ultrafilters.Higher.Lambda
