module

public import Idempotent_Ultrafilters.FcIntoLambdaSyntax

/-! # Application of program names commutes with translation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace IntoLambda
open Degree Ty
open scoped Lambda

noncomputable section

open Lambda.RecOnly (arity)
variable {n : ℕ}

def promote {Ξ : Lambda.Ctx} (k : ℕ) (t : Lambda.Term Ξ (arity k)) :
    Lambda.Term Ξ (numeric k) :=
  cast (congrArg (Lambda.Term Ξ) (arity_eq k)) t

theorem promote_app {Ξ : Lambda.Ctx} (k : ℕ) (t : Lambda.Term Ξ (arity (k+1)))
    (x : Lambda.Term Ξ Lambda.N) :
    (promote (k+1) t).app x = promote k (t.app x) := by
  have aux {a b : Lambda.Ty} (e : a = b) (f : Lambda.Term Ξ (Lambda.N ⇒ₜ a)) :
      (cast (congrArg (Lambda.Term Ξ) (congrArg (Lambda.N ⇒ₜ ·) e)) f).app x =
        cast (congrArg (Lambda.Term Ξ) e) (f.app x) := by
    cases e
    rfl
  exact aux (arity_eq k) t

theorem promote_inject (p : PRCode n) (Ξ : Lambda.Ctx) :
    Lambda.Term.inject Ξ (compiled p) = promote n (Lambda.Term.inject Ξ p.compile) := by
  have aux {a b : Lambda.Ty} (e : a = b) (t : Lambda.Term [] a) :
      Lambda.Term.inject Ξ (cast (congrArg (Lambda.Term []) e) t) =
        cast (congrArg (Lambda.Term Ξ) e) (Lambda.Term.inject Ξ t) := by
    cases e
    rfl
  exact aux (arity_eq n) p.compile

def pad : {k : ℕ} → (Fin k → Term Γ N) → Fin (k+1) → Lambda.Term (context Γ) Lambda.N
  | 0,_ => fun _ => .zero
  | _+1,x => Fin.cons (term (x 0)) (pad (Fin.tail x))

theorem pad_input (x : Fin n → Term Γ N) (i : Fin n) :
    pad x i.castSucc = term (x i) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change pad x i.castSucc.succ = _
      rw [pad]
      erw [Fin.cons_succ]
      exact ih _ _

theorem term_feed (f : Term Γ (low (n+1))) (x : Fin n → Term Γ N)
    (t : Lambda.Term (context Γ) (arity (n+1))) (h : term f = promote (n+1) t) :
    term (Programs.feed f x) = PRCode.supply (n+1) t (pad x) := by
  induction n with
  | zero =>
    change (term f).app Lambda.Term.zero = t.app Lambda.Term.zero
    rw [h]; rfl
  | succ n ih =>
    rw [Programs.feed,PRCode.supply]
    apply ih
    change (term f).app (term (x 0)) = _
    rw [h]
    exact promote_app _ _ _

def taggedArgs (x : Fin n → Term Γ N) : Fin (n+3) → Lambda.Term (context Γ) Lambda.N :=
  Fin.cons .zero (Fin.cons .zero (pad x))

theorem term_run (p : PRCode n) (x : Fin n → Term Γ N) :
    term (Programs.run p x) = (tagged p).call (taggedArgs x) := by
  rw [Programs.run,PRCode.call,taggedArgs,PRCode.supply,Fin.cons_zero,Fin.tail_cons,
    PRCode.supply,Fin.cons_zero,Fin.tail_cons]
  apply term_feed
  change ((Lambda.Term.inject (context Γ)
    (symbol (n+2) (Programs.symbol p) (Programs.primitive p))).app .zero).app .zero = _
  rw [symbol_tag,promote_inject,promote_app,promote_app]

open Lambda.Henkin

theorem val_run (C : Chain .recursion) (e : Assignment C.tower (context Γ))
    (p : PRCode n) (x : Fin n → Term Γ N) :
    C.val e (term (Programs.run p x)) = C.programs.run p (fun i => C.val e (term (x i))) := by
  erw [term_run,PRCode.val_call,run_tagged]
  simp only [taggedArgs,Fin.cons_zero,Fin.cons_succ,pad_input]
  exact C.programs.branch_zero _ _

end
end IntoLambda

end Idempotent_Ultrafilters.Higher.Fc
