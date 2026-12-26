module

public import Idempotent_Ultrafilters.ArithmeticFullSubst

/-!
# The full standard model of finite-type arithmetic

Here numerical choice ranges over arbitrary functions. In particular a
real given as a parameter need not be an arithmetic real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx} {σ τ : Ty} {rules : ArithmeticRules}

private theorem fill (s : ℕ → Term Γ N) (γ : Env Γ) (p : Pure) :
    eval (p.fill s) γ = p.val (fun i => eval (s i) γ) := by
  induction p <;> simp_all only [Pure.val,Pure.fill,eval] <;> rfl

theorem equation {x y : Term Γ σ} (a : Equation Γ x y rules) (γ : Env Γ) :
    eval x γ = eval y γ := by
  cases a with
  | arithmetic p q e s => exact (fill s γ p).trans ((e.sound _).trans (fill s γ q).symm)
  | beta b x => exact (eval_subst b (Attaches.single x γ)).symm
  | eta f =>
    rw [eval]
    funext z
    rw [eval,eval_wk]
    rfl
  | recZero | recStep | K | S => rfl

theorem holds_choice (p : Form (N::σ::Γ)) (γ : Env Γ) : holds (choice σ p) γ := by
  intro h
  change ∀ x : Full σ, ∃ n : ℕ, holds p (cons (cons γ x) (σ := N) n) at h
  choose f hf using h
  refine ⟨f,fun x => (holds_subst p (r := choose σ) ?_).mpr (hf x)⟩
  intro υ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

def Satisfies (H : List (Form Γ)) (γ : Env Γ) : Prop := ∀ p ∈ H, holds p γ

variable {H : List (Form Γ)} {γ : Env Γ} {p : Form Γ}

theorem Satisfies.push (h : Satisfies H γ) (e : holds p γ) :
    Satisfies (p::H) γ := List.forall_mem_cons.mpr ⟨e,h⟩

theorem Satisfies.lift (h : Satisfies H γ) (x : Full τ) :
    Satisfies (up H τ) (cons γ x) := by
  intro q m
  obtain ⟨a,d,rfl⟩ := List.mem_map.mp m
  exact (holds_wk a γ x).mpr (h _ d)

theorem sound {full : Bool} (d : Proof full H p rules) (e : Env Γ) (h : Satisfies H e) :
    holds p e := by
  induction d with
  | hyp a => exact h _ a
  | intro _ ih => exact fun a => ih e (h.push a)
  | mp _ _ ih jh => exact ih e h (jh e h)
  | classical _ ih => exact Classical.byContradiction fun a => ih e (h.push a)
  | conj _ _ ih jh => exact ⟨ih e h,jh e h⟩
  | left _ ih => exact (ih e h).1
  | right _ ih => exact (ih e h).2
  | gen _ ih => exact fun x => ih _ (h.lift x)
  | spec x _ ih => exact (holds_inst _ x e).mpr (ih e h (eval x e))
  | witness x _ ih => exact ⟨eval x e,(holds_inst _ x e).mp (ih e h)⟩
  | obtain _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih e h
    exact (holds_wk _ e x).mp (jh _ ((h.lift x).push hx))
  | refl x => exact (holds_equal x x e).mpr rfl
  | replace p _ _ ih jh =>
    rw [holds_inst,← ((holds_equal _ _ _).mp (ih e h))]
    exact (holds_inst _ _ _).mp (jh e h)
  | defining a => exact (holds_equal _ _ _).mpr (equation a e)
  | nonzero x => exact Nat.succ_ne_zero (eval x e)
  | injective x y => exact @Nat.succ.inj (eval x e) (eval y e)
  | induction p _ _ _ ih jh =>
    intro n
    change ℕ at n
    induction n with
    | zero => exact (holds_inst p _ e).mp (ih e h)
    | succ n hn =>
      apply (holds_subst p (r := advance) (δ := cons e (σ := N) n) ?_).mp
      · exact jh _ ((h.lift (τ := N) n).push hn)
      intro υ v
      cases v <;> rfl
  | ac p _ _ => exact holds_choice p e

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
