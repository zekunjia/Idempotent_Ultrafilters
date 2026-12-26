module

public import Idempotent_Ultrafilters.FcIntoLambdaSymbols
public import Idempotent_Ultrafilters.LambdaBracket

/-! # Interpreting the degree-two syntax in the full finite-type language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree Ty
open scoped Lambda

noncomputable section

abbrev context (Γ : Ctx) : Lambda.Ctx := Γ.map embed

variable {Γ Δ : Ctx} {t u : Ty}

def variableOf : {Γ : Ctx} → {t : Ty} → Var Γ t → Lambda.Var (context Γ) (embed t)
  | _, _, .here => .zero
  | _, _, .there v => .succ (variableOf v)

def numeral {Ξ : Lambda.Ctx} : ℕ → Lambda.Term Ξ Lambda.N
  | 0 => .zero
  | n+1 => .succ (numeral n)

/-- Realize the type identity for application by reducing the arity. -/
def app {Ξ : Lambda.Ctx} (n : ℕ) (t : Ty) (f : Lambda.Term Ξ (embed (arr n t)))
    (x : Lambda.Term Ξ (numeric n)) : Lambda.Term Ξ (embed t) := by
  cases n <;> cases t <;> exact f.app x

def kConst {Ξ : Lambda.Ctx} (r s : ℕ) :
    Lambda.Term Ξ (embed (arr r (arr s (low r)))) := by
  cases r <;> cases s <;> exact .K _ _

def term : {t : Ty} → Term Γ t → Lambda.Term (context Γ) (embed t)
  | _, .var v => .var (variableOf v)
  | _, .num n => numeral n
  | _, .prim k f h => .inject _ (symbol k f h)
  | _, .recursor => .recConst
  | _, .K r s => kConst r s
  | _, .S k => .S Lambda.N Lambda.N (numeric k)
  | _, .app n t a b => app n t (term a) (term b)

def formula : {Γ : Ctx} → Form Γ → Lambda.Form (context Γ)
  | _, .eq (t := t) a b => Lambda.Equal (embed t) (term a) (term b)
  | _, .bot => .bot
  | _, .imp p q => .imp (formula p) (formula q)
  | _, .and p q => .and (formula p) (formula q)
  | _, .all t p => .all (embed t) (formula p)
  | _, .ex t p => .ex (embed t) (formula p)

theorem term_unindexed (a : Term Γ t) : (term a).Unindexed := by
  induction a with
  | var => trivial
  | num n =>
    change (numeral (Ξ := context Γ) n).Unindexed
    induction n with
    | zero => trivial
    | succ _ ih => exact ih
  | prim k f h =>
    exact ((symbol k f h).unindexed_rename (Δ := context Γ) (fun v => nomatch v)).mpr
      (symbol_spec k f h).1
  | recursor => exact ⟨trivial,trivial,trivial⟩
  | K r s => cases r <;> cases s <;> trivial
  | S => exact ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  | app n t _ _ ih jh => cases n <;> cases t <;> exact ⟨ih,jh⟩

private theorem eq_unindexed {Ξ : Lambda.Ctx} {τ : Lambda.Ty} {a b : Lambda.Term Ξ τ}
    (ha : a.Unindexed) (hb : b.Unindexed) : (Lambda.Equal τ a b).Unindexed := by
  induction τ generalizing Ξ with
  | N => exact ⟨ha,hb⟩
  | arr σ τ ih jh =>
    rw [Lambda.Equal,Lambda.Form.Unindexed]
    exact jh ⟨(a.unindexed_rename _).mpr ha,trivial⟩ ⟨(b.unindexed_rename _).mpr hb,trivial⟩

theorem formula_unindexed (p : Form Γ) : (formula p).Unindexed := by
  induction p with
  | eq a b => exact eq_unindexed (term_unindexed a) (term_unindexed b)
  | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩
  | all _ _ ih | ex _ _ ih => exact ih

theorem qf {p : Form Γ} (h : QF p) : Lambda.QF (formula p) := by
  induction h with
  | eq a b => exact .eq (term a) (term b)
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

end

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
