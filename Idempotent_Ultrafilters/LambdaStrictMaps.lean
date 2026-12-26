module

public import Idempotent_Ultrafilters.LambdaStrictSyntax

/-! # Composition and lifting of three-sort substitutions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def shift : Subst Γ (σ :: Γ) := fun v => .var (.succ v)
def seq (r : Subst Γ Δ) (s : Subst Δ Θ) : Subst Γ Θ := fun v => (r v).subst s

theorem Map.shift : Map (Strict.shift (Γ := Γ) (σ := σ)) := fun _ h => .var h _

theorem Map.seq {r : Subst Γ Δ} {s : Subst Δ Θ} (a : Map r) (b : Map s) :
    Map (Strict.seq r s) := fun v h => (a v h).subst b

theorem seq_left (r : Subst Γ Δ) : @seq _ _ _ Term.var r = @r := rfl

theorem seq_right (r : Subst Γ Δ) : @seq _ _ _ r Term.var = @r := by
  funext _ v
  exact (r v).subst_id

theorem seq_assoc (r : Subst Γ Δ) (s : Subst Δ Θ) (t : Subst Θ Ξ) :
    @seq _ _ _ (seq r s) t = @seq _ _ _ r (seq s t) := by
  funext _ v
  exact (r v).subst_subst s t

def Square (r : Subst Γ Δ) (s : Subst Γ Θ) (t : Subst Δ Ξ) (u : Subst Θ Ξ) :=
  @seq _ _ _ s u = @seq _ _ _ r t

theorem Square.comp {r : Subst Γ Δ} {s : Subst Γ Θ} {t : Subst Δ Ξ} {u : Subst Θ Ξ}
    {Λ : Ctx} {s' : Subst Θ Ω} {t' : Subst Ξ Λ} {u' : Subst Ω Λ}
    (e : Square r s t u) (f : Square u s' t' u') :
    Square r (seq s s') (seq t t') u' := by
  unfold Square at *
  rw [seq_assoc,f,← seq_assoc,e,seq_assoc]

theorem Square.id (r : Subst Γ Δ) : Square r Term.var Term.var r := by
  rw [Square,seq_left,seq_right]

theorem Square.lift (r : Subst Γ Δ) :
    Square r (shift (σ := σ)) shift (Subst.lift r) := by
  funext _ v
  exact (r v).wk_eq_subst

theorem Square.term {r : Subst Γ Δ} {s : Subst Γ Θ} {t : Subst Δ Ξ} {u : Subst Θ Ξ}
    (e : Square r s t u) (x : Term Γ σ) :
    (x.subst s).subst u = (x.subst r).subst t := by
  rw [Term.subst_subst,Term.subst_subst]
  exact congrArg (fun w : Subst Γ Ξ => x.subst w) e

end Idempotent_Ultrafilters.Higher.Lambda.Strict
