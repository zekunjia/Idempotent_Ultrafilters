module

public import Idempotent_Ultrafilters.LambdaStrictBind
public import Idempotent_Ultrafilters.LambdaStrictReify

/-! # Initial values for free variables and three-sort readback -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def blank : (σ : Ty) → {Γ : Ctx} → Val σ Γ
  | .N, _ => Term.zero
  | .arr _ τ, _ => fun _ => blank τ

theorem blank_rel (σ : Ty) (r : Subst Γ Δ) : Rel σ r (blank σ) (blank σ) := by
  induction σ with
  | N => exact ⟨.zero,.zero⟩
  | arr _ _ _ ih => exact fun _ _ _ => ih

def seed : {σ : Ty} → Var Γ σ → Family σ Γ
  | .N, v => number (.var v)
  | .arr .N .N, v => real (.var v)
  | .arr (.arr .N .N) .N, v => functional (.var v)
  | σ, _ => fun _ => blank σ

def reduce : {σ : Ty} → Term Γ σ → Term Γ σ
  | .N, x => eval x seed
  | .arr .N .N, x => readR (run x seed)
  | .arr (.arr .N .N) .N, x => readF (run x seed)
  | _, x => x

theorem seed_high (s : ¬Small σ) (i : Var Γ σ) : @seed _ _ i = fun {_} _ => blank σ := by
  unfold seed
  split <;> first | rfl | exact (s (by simp [Small,R,F])).elim

theorem seed_related {v : Var Γ σ} {w : Var Δ σ} {r : Subst Γ Δ}
    (e : r v = .var w) : Along r (seed v) (seed w) := by
  by_cases s : Small σ
  · have b : Agrees r (.var v) (.var w) :=
      ⟨.var s _,by rw [Term.subst,e]; exact .var s _⟩
    rcases s with rfl|rfl|rfl
    · exact b.number
    · exact b.real
    · exact b.functional
  rw [seed_high s,seed_high s]
  intro _ _ _ _ u _ _ _ _
  exact blank_rel σ u

theorem seed_match : Match (Γ := Γ) Term.var seed seed :=
  fun _ => seed_related rfl

theorem reduce_fit {x : Term Γ σ} (s : Small σ) : Fit (reduce x) := by
  rcases s with rfl|rfl|rfl
  · exact (Match.eval seed_match Map.id x).1
  · exact ((Match.run seed_match x).readR Map.id).source
  · exact ((Match.run seed_match x).readF Map.id).source

end Idempotent_Ultrafilters.Higher.Lambda.Strict
