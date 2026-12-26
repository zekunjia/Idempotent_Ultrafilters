module

public import Idempotent_Ultrafilters.ArithmeticFullSubst

/-!
# Expansion is valid for unrestricted function inputs

The two interpretations agree on the behavior of any closed numerical
program. The argument does not assume that every real in the full model
belongs to the smaller one.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx} {σ τ : Ty}

def Related : (t : Ty) → Full t → t.den → Prop
  | N, i, j => i = j
  | .arr a b, f, g => ∀ x y, Related a x y → Related b (f x) (g y)

def Parallel (γ : Env Γ) (e : ctx Γ) := ∀ {t} (v : Var Γ t), Related t (γ v) (v.interp e)

theorem related (t : Term Γ σ) {γ : Env Γ} {e : ctx Γ} (h : Parallel γ e) :
    Related σ (eval t γ) (t.interp e) := by
  induction t with
  | var v => exact h v
  | app f x ih jh => exact ih h _ _ (jh h)
  | lam t ih =>
    intro x y a
    apply ih
    intro u v
    cases v with
    | zero => exact a
    | succ v => exact h v
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ (ih h)
  | @prim _ f _ => exact fun _ _ a => congrArg f a
  | @bin _ f _ => exact fun _ _ a _ _ b => congrArg₂ f a b
  | recursor a f n ih jh kh =>
    have i : eval n γ = n.interp e := kh h
    have b : eval a γ = a.interp e := ih h
    have c : eval f γ = fun (i y : ℕ) => f.interp e i y :=
      funext fun k => funext fun y => jh h k k rfl y y rfl
    rw [Related,eval,Term.interp_recursor,i,b,c]

def empty : Env [] := fun v => nomatch v

theorem closed (t : Term [] σ) (γ : Env Γ) :
    Related σ (eval (Term.inject Γ t) γ) (t.interp ()) := by
  rw [Term.inject,eval_rename t _ empty γ (fun v => nomatch v)]
  exact related t (fun v => nomatch v)

theorem eval_expand (L : Expansion) (t : Term Γ σ) (γ : Env Γ) :
    eval (t.expand L) γ = eval t γ := by
  induction t with
  | var | zero => rfl
  | prim h =>
    funext i
    refine Eq.trans ?_ ((L.unary h).property.2 () i)
    exact closed (L.unary h).val γ i i rfl
  | bin h =>
    funext i j
    refine Eq.trans ?_ ((L.binary h).property.2 () i j)
    exact closed (L.binary h).val γ i i rfl j j rfl
  | app _ _ ih jh => rw [Term.expand,eval,eval,ih γ,jh γ]
  | succ _ ih => rw [Term.expand,eval,eval,ih γ]
  | recursor _ _ _ ih jh kh => rw [Term.expand,eval,eval,ih γ,jh γ,kh γ]
  | lam t ih =>
    rw [Term.expand,eval,eval]
    funext z
    exact ih _

theorem holds_expand (L : Expansion) (p : Form Γ) (γ : Env Γ) :
    holds (p.expand L) γ ↔ holds p γ := by
  induction p with
  | eq x y => rw [Form.expand,holds,holds,eval_expand,eval_expand]
  | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih _) (jh _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all _ _ ih => exact forall_congr' fun _ => ih _
  | ex _ _ ih => exact exists_congr fun _ => ih _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
