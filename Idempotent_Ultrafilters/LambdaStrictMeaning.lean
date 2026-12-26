module

public import Idempotent_Ultrafilters.LambdaStrictSeed
public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-! # The recursion calculus proves the equations of the evaluator

Arrows are tested against all arguments whose interpretation is stable
under substitution. At the observable types the readback and reflection
operations preserve this relation, using extensionality at fresh variables.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

def Rep : (σ : Ty) → {Γ : Ctx} → Term Γ σ → Val σ Γ → Prop
  | .N, _, x, v => Bare [] (.eq x v)
  | .arr a b, Γ, x, v => ∀ (z : Term Γ a) (f : Family a Γ),
    (∀ {Δ : Ctx} (s : Subst Γ Δ), Rep a (z.subst s) (f s)) → Rep b (x.app z) (v f)

def Represents (x : Term Γ σ) (f : Family σ Γ) : Prop :=
  ∀ {Δ : Ctx} (s : Subst Γ Δ), Rep σ (x.subst s) (f s)

def Interprets (ρ : Subst Γ Δ) (e : Store Γ Δ) : Prop :=
  ∀ {σ : Ty} (v : Var Γ σ), Represents (ρ v) (e v)

theorem Rep.replace {x y : Term Γ σ} {v : Val σ Γ} (h : Rep σ x v)
    (d : Bare [] (Equal σ y x)) : Rep σ y v := by
  induction σ with
  | N => exact d.extTrans h
  | arr a b _ ih =>
    intro z f g
    exact ih (h z f g) (d.fn z)

theorem Represents.here {x : Term Γ σ} {f : Family σ Γ} (h : Represents x f) :
    Rep σ x (f Term.var) := by
  simpa only [Term.subst_id] using h Term.var

theorem Represents.number (x : Term Γ N) : Represents x (number x) :=
  fun _ => Proof.eqRefl _

theorem Represents.readN {x : Term Γ N} {f : Family N Γ} (h : Represents x f) :
    Bare [] (Equal N x (readN f)) := h.here

private theorem absorb {x : Term Γ (σ ⇒ₜ τ)} {b : Term (σ :: Γ) τ}
    (d : Bare [] (Equal τ (x.wk.app (.var .zero)) b)) :
    Bare [] (Equal (σ ⇒ₜ τ) x b.lam) := by
  unfold Bare
  rw [Equal]
  exact .gen (d.extTrans b.beta_newest.extSym)

theorem Represents.readR {x : Term Γ R} {f : Family R Γ} (h : Represents x f) :
    Bare [] (Equal R x (readR f)) := by
  apply absorb
  rw [Term.wk_eq_subst]
  exact h shift _ _ (Represents.number (.var .zero))

theorem Represents.real (x : Term Γ R) : Represents x (real x) := by
  intro Δ s z f h
  exact (Represents.readN h).extArg (x.subst s)

theorem Represents.readF {x : Term Γ F} {f : Family F Γ} (h : Represents x f) :
    Bare [] (Equal F x (readF f)) := by
  apply absorb
  rw [Term.wk_eq_subst]
  exact h shift _ _ (Represents.real (.var .zero))

theorem Represents.functional (x : Term Γ F) : Represents x (functional x) := by
  intro Δ s z f h
  exact (Represents.readR h).extArg (x.subst s)

theorem Represents.step {x : Term Γ (N ⇒ₜ R)} {f : Family (N ⇒ₜ R) Γ} (h : Represents x f) :
    Bare [] (Equal (N ⇒ₜ R) x (steps f).lam.lam) := by
  apply absorb
  apply absorb
  change Bare [] (Equal N ((x.wk.wk.app (.var (.succ .zero))).app (.var .zero)) _)
  rw [Term.wk_eq_subst,Term.wk_eq_subst,Term.subst_subst]
  exact h (seq shift shift) _ _ (Represents.number (.var (.succ .zero)))
    _ _ (Represents.number (.var .zero))

variable {ρ : Subst Γ Δ} {e : Store Γ Δ}

theorem Interprets.pull (h : Interprets ρ e) (s : Subst Δ Θ) :
    Interprets (seq ρ s) (Strict.pull e s) := by
  intro σ v Ξ t
  change Rep σ (((ρ v).subst s).subst t) _
  rw [Term.subst_subst]
  exact h v (seq s t)

theorem Interprets.push (h : Interprets ρ e) {x : Term Δ σ} {f : Family σ Δ}
    (d : Represents x f) :
    Interprets (seq (Subst.lift ρ) (Subst.single x)) (Strict.push e f) := by
  intro τ v
  cases v with
  | zero => exact d
  | succ v =>
    change Represents ((ρ v).wk.inst x) (e v)
    rw [Term.drop_wk]
    exact h v

private theorem successor {x y : Term Γ N} (d : Bare [] (Equal N x y)) :
    Bare [] (Equal N x.succ y.succ) := by
  have β (z : Term Γ N) : Bare [] (Equal N (Term.suc.app z) z.succ) :=
    .defining (.beta (.succ (.var .zero)) z)
  exact ((β x).extSym.extTrans (d.extArg Term.suc)).extTrans (β y)

private theorem recurrence {x y i j : Term Γ N} {f g : Term Γ (N ⇒ₜ R)}
    (d : Bare [] (Equal N x y)) (e : Bare [] (Equal (N ⇒ₜ R) f g))
    (k : Bare [] (Equal N i j)) :
    Bare [] (Equal N (.recursor x f i) (.recursor y g j)) := by
  have b := ((d.extArg Term.recConst).fn f).extTrans (e.extArg (Term.recConst.app y))
  have c := (b.fn i).extTrans (k.extArg ((Term.recConst.app y).app g))
  exact ((Term.recConst_apply x f i).extSym.extTrans c).extTrans (Term.recConst_apply y g j)

theorem Interprets.eval (d : Interprets ρ e) (x : Term Γ σ) (h : x.Unindexed) :
    Rep σ (x.subst ρ) (Strict.eval x e) := by
  induction x generalizing Δ with
  | var v => exact Represents.here (d v)
  | zero => exact Proof.eqRefl _
  | prim | bin => exact False.elim h
  | succ x ih => exact successor (ih d h)
  | app f x ih jh =>
    apply ih d h.1 (x.subst ρ) (run x e)
    intro Θ s
    rw [Term.subst_subst]
    exact jh (d.pull s) h.2
  | lam b ih =>
    intro z f m
    have β : Bare [] (Equal _ (((b.subst (Subst.lift ρ)).lam).app z)
        ((b.subst (Subst.lift ρ)).inst z)) := .defining (.beta _ _)
    refine Rep.replace ?_ β
    rw [Term.inst,Term.subst_subst]
    exact ih (d.push m) h
  | recursor a f i ih jh kh =>
    have m : Represents (f.subst ρ) (run f e) := by
      intro Θ s
      rw [Term.subst_subst]
      exact jh (d.pull s) h.2.1
    exact recurrence (ih d h.1) m.step (kh d h.2.2)

theorem Interprets.run (d : Interprets ρ e) (x : Term Γ σ) (h : x.Unindexed) :
    Represents (x.subst ρ) (Strict.run x e) := by
  intro Θ s
  rw [Term.subst_subst]
  exact Interprets.eval (d.pull s) x h

theorem seed_interprets (ctx : ∀ σ ∈ Γ, Small σ) :
    Interprets (Γ := Γ) Term.var seed := by
  intro σ v
  rcases ctx σ v.in_context with rfl|rfl|rfl
  · exact Represents.number (.var v)
  · exact Represents.real (.var v)
  · exact Represents.functional (.var v)

/-- The observable fragment of readback agrees with the original term. -/
theorem reduce_equal (ctx : ∀ σ ∈ Γ, Small σ) (k : Small σ) (x : Term Γ σ) (h : x.Unindexed) :
    Bare [] (Equal σ x (reduce x)) := by
  have d : Represents x (run x seed) := by
    have w : Represents (x.subst Term.var) (run x seed) :=
      Interprets.run (seed_interprets ctx) x h
    rwa [Term.subst_id] at w
  rcases k with rfl|rfl|rfl
  · exact d.here
  · exact d.readR
  · exact d.readF

theorem reduce_proof (ctx : ∀ σ ∈ Γ, Small σ) (x : Term Γ N) (h : x.Unindexed) :
    Bare [] (.eq x (reduce x)) := reduce_equal ctx (.inl rfl) x h

end Idempotent_Ultrafilters.Higher.Lambda.Strict
