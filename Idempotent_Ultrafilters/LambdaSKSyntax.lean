module

public import Idempotent_Ultrafilters.LambdaBracket
public import Idempotent_Ultrafilters.LambdaTransport

/-! # Equations of the unindexed typed combinatory language

The ambient term representation implements the five primitive constants as
closed terms. Conversions need no abstraction, indexed arithmetic symbols,
or arbitrary conversions of the ambient lambda calculus.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ : Ctx} {σ τ υ : Ty}

abbrev Fit (x : Term Γ σ) := Combinatory x ∧ x.Unindexed

def Map (r : Subst Γ Δ) := ∀ {τ} (v : Var Γ τ), Fit (r v)

namespace Fit

theorem var (v : Var Γ σ) : Fit (.var v) := ⟨.var v,trivial⟩

theorem K (σ τ : Ty) : Fit (Term.K (Γ := Γ) σ τ) := ⟨.K _ _,trivial⟩

theorem S (σ τ υ : Ty) : Fit (Term.S (Γ := Γ) σ τ υ) :=
  ⟨.S _ _ _,⟨trivial,trivial⟩,trivial,trivial⟩

theorem zero : Fit (Term.zero (Γ := Γ)) := ⟨.zero,trivial⟩

theorem suc : Fit (Term.suc (Γ := Γ)) := ⟨.suc,trivial⟩

theorem recConst : Fit (Term.recConst (Γ := Γ)) := ⟨.recConst,trivial,trivial,trivial⟩

theorem app {f : Term Γ (σ ⇒ₜ τ)} {a : Term Γ σ} (d : Fit f) (e : Fit a) :
    Fit (f.app a) := ⟨.app d.1 e.1,d.2,e.2⟩

theorem subst {x : Term Γ σ} (d : Fit x) {r : Subst Γ Δ} (h : Map r) : Fit (x.subst r) := by
  obtain ⟨d,u⟩ := d
  induction d with
  | var v => exact h v
  | K a b => exact K a b
  | S a b c => exact S a b c
  | zero => exact zero
  | suc => exact suc
  | recConst => exact recConst
  | prim | bin => exact False.elim u
  | app _ _ ih jh => exact app (ih u.1) (jh u.2)

theorem wk {x : Term Γ σ} (d : Fit x) : Fit (x.wk (τ := τ)) := by
  rw [Term.wk_eq_subst]
  exact d.subst (fun _ => var _)

end Fit

theorem Map.lift {r : Subst Γ Δ} (h : Map r) : Map (Subst.lift (τ := τ) r) := by
  intro σ v
  cases v with
  | zero => exact .var _
  | succ v => exact (h v).wk

theorem Map.single {x : Term Γ σ} (h : Fit x) : Map (Subst.single x) := by
  intro τ v
  cases v with
  | zero => exact h
  | succ v => exact .var _

theorem Map.id : Map (Γ := Γ) Term.var := fun v => .var v

inductive Conv : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Term Γ σ → Prop where
  | refl {Γ : Ctx} {σ : Ty} {x : Term Γ σ} : Fit x → Conv x x
  | app {Γ : Ctx} {σ τ : Ty} {f g : Term Γ (σ ⇒ₜ τ)} {x y : Term Γ σ} :
      Conv f g → Conv x y → Conv (f.app x) (g.app y)
  | K {Γ : Ctx} {σ τ : Ty} {x : Term Γ σ} {y : Term Γ τ} :
      Fit x → Fit y → Conv (((Term.K σ τ).app x).app y) x
  | S {Γ : Ctx} {σ τ υ : Ty} {f : Term Γ (σ ⇒ₜ τ ⇒ₜ υ)}
      {g : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ} :
      Fit f → Fit g → Fit x →
      Conv ((((Term.S σ τ υ).app f).app g).app x) ((f.app x).app (g.app x))
  | recZero {Γ : Ctx} {a : Term Γ N} {f : Term Γ (N ⇒ₜ R)} :
      Fit a → Fit f → Conv (((Term.recConst.app a).app f).app .zero) a
  | recStep {Γ : Ctx} {a i : Term Γ N} {f : Term Γ (N ⇒ₜ R)} :
      Fit a → Fit f → Fit i → Conv (((Term.recConst.app a).app f).app (Term.suc.app i))
        ((f.app i).app (((Term.recConst.app a).app f).app i))
  | ext {Γ : Ctx} {σ τ : Ty} {f g : Term Γ (σ ⇒ₜ τ)} :
      Fit f → Fit g → Conv (f.wk.app (.var .zero)) (g.wk.app (.var .zero)) → Conv f g
  | symm {Γ : Ctx} {σ : Ty} {x y : Term Γ σ} : Conv x y → Conv y x
  | trans {Γ : Ctx} {σ : Ty} {x y z : Term Γ σ} : Conv x y → Conv y z → Conv x z
  | subst {Γ Δ : Ctx} {σ : Ty} {x y : Term Γ σ} (e : Conv x y) {r t : Subst Γ Δ}
      (h : ∀ {τ} (v : Var Γ τ), Conv (r v) (t v)) : Conv (x.subst r) (y.subst t)

namespace Conv

variable {x y : Term Γ σ}

theorem fit (e : Conv x y) : Fit x ∧ Fit y := by
  induction e with
  | refl h => exact ⟨h,h⟩
  | app _ _ ih jh => exact ⟨ih.1.app jh.1,ih.2.app jh.2⟩
  | K hx hy => exact ⟨.app (.app (.K _ _) hx) hy,hx⟩
  | S hf hg hx => exact ⟨.app (.app (.app (.S _ _ _) hf) hg) hx,(hf.app hx).app (hg.app hx)⟩
  | recZero ha hf => exact ⟨.app (.app (.app .recConst ha) hf) .zero,ha⟩
  | recStep ha hf hi =>
    have d := (Fit.recConst.app ha).app hf
    exact ⟨d.app (.app .suc hi),(hf.app hi).app (d.app hi)⟩
  | ext hf hg _ _ => exact ⟨hf,hg⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  | subst _ _ ih jh => exact ⟨ih.1.subst (fun v => (jh v).1),ih.2.subst (fun v => (jh v).2)⟩

theorem left (e : Conv x y) : Fit x := e.fit.1
theorem right (e : Conv x y) : Fit y := e.fit.2

theorem wk (e : Conv x y) : Conv (x.wk (τ := τ)) y.wk := by
  rw [Term.wk_eq_subst,Term.wk_eq_subst]
  exact e.subst (fun _ => .refl (.var _))

end Conv

end Idempotent_Ultrafilters.Higher.Lambda.SK
