module

public import Idempotent_Ultrafilters.LambdaFormSubst

/-!
# First-order arithmetic inside the typed language

Arguments to real parameters are numerical terms, and such parameters
occur only in applications. Renaming them preserves this restriction;
substituting a general higher-type expression for them need not.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

inductive ArTerm {Γ : Ctx} : Term Γ N → Prop
  | var (v : Var Γ N) : ArTerm (.var v)
  | zero : ArTerm .zero
  | succ {t : Term Γ N} : ArTerm t → ArTerm (.succ t)
  | prim {f : ℕ → ℕ} (hf : Primrec f) {t : Term Γ N} :
      ArTerm t → ArTerm (.app (.prim hf) t)
  | bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) {t u : Term Γ N} :
      ArTerm t → ArTerm u → ArTerm (.app (.app (.bin hf) t) u)
  | read (v : Var Γ R) {t : Term Γ N} : ArTerm t → ArTerm (.app (.var v) t)

inductive Arithmetic : {Γ : Ctx} → Form Γ → Prop
  | eq {Γ : Ctx} {x y : Term Γ N} : ArTerm x → ArTerm y → Arithmetic (.eq x y)
  | bot {Γ : Ctx} : Arithmetic (.bot (Γ := Γ))
  | imp {Γ : Ctx} {p q : Form Γ} : Arithmetic p → Arithmetic q → Arithmetic (.imp p q)
  | and {Γ : Ctx} {p q : Form Γ} : Arithmetic p → Arithmetic q → Arithmetic (.and p q)
  | all {Γ : Ctx} {p : Form (N :: Γ)} : Arithmetic p → Arithmetic (.all N p)
  | ex {Γ : Ctx} {p : Form (N :: Γ)} : Arithmetic p → Arithmetic (.ex N p)

structure ArSubst {Γ Δ : Ctx} (ρ : Subst Γ Δ) : Prop where
  num : ∀ v : Var Γ N, ArTerm (ρ v)
  real : ∀ v : Var Γ R, ∃ w : Var Δ R, ρ v = .var w

variable {Γ Δ : Ctx} {ρ : Subst Γ Δ} {σ : Ty} {t : Term Γ N} {p : Form Γ}

theorem ArTerm.subst (ht : ArTerm t) (hρ : ArSubst ρ) : ArTerm (t.subst ρ) := by
  induction ht with
  | var v => exact hρ.num v
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | prim hf _ ih => exact .prim hf ih
  | bin hf _ _ ih jh => exact .bin hf ih jh
  | read v _ ih =>
    obtain ⟨w,e⟩ := hρ.real v
    rw [Term.subst,Term.subst,e]
    exact .read w ih

theorem ArTerm.wk (ht : ArTerm t) : ArTerm (t.wk (τ := σ)) := by
  induction ht with
  | var v => exact .var v.succ
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | prim hf _ ih => exact .prim hf ih
  | bin hf _ _ ih jh => exact .bin hf ih jh
  | read v _ ih => exact .read v.succ ih

theorem ArSubst.lift (hρ : ArSubst ρ) : ArSubst (Subst.lift (τ := σ) ρ) := by
  constructor
  · intro v
    cases v with
    | zero => exact .var .zero
    | succ v => exact (hρ.num v).wk
  · intro v
    cases v with
    | zero => exact ⟨.zero,rfl⟩
    | succ v =>
      obtain ⟨w,e⟩ := hρ.real v
      exact ⟨.succ w,by rw [Subst.lift,e]; rfl⟩

theorem Arithmetic.subst (hp : Arithmetic p) (hρ : ArSubst ρ) : Arithmetic (p.subst ρ) := by
  induction hp generalizing Δ with
  | eq hx hy => exact .eq (hx.subst hρ) (hy.subst hρ)
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp (ih hρ) (jh hρ)
  | and _ _ ih jh => exact .and (ih hρ) (jh hρ)
  | all _ ih => exact .all (ih hρ.lift)
  | ex _ ih => exact .ex (ih hρ.lift)

theorem Arithmetic.numerical (hp : Arithmetic p) : Numerical p := by
  induction hp with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
