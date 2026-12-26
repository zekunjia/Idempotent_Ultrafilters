module

public import Idempotent_Ultrafilters.LambdaRules

/-!
# Transport of derivations through substitutions

Substituting simultaneously into the hypotheses and conclusion of a derivation
preserves both the restricted and the unrestricted rules. The steps for
induction and numerical choice commute with substitution under their binders.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {rules : ArithmeticRules}

variable {Γ Δ : Ctx} {H : List (Form Γ)} {p : Form Γ} {full : Bool} {σ : Ty}

theorem QF.subst (h : QF p) (ρ : Subst Γ Δ) : QF (p.subst ρ) := by
  induction h with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

theorem Pure.fill_subst (q : Pure) (s : ℕ → Term Γ N) (ρ : Subst Γ Δ) :
    (q.fill s).subst ρ = q.fill (fun i => (s i).subst ρ) := by
  induction q <;> simp only [fill, Term.subst, *]

theorem Equation.subst {x y : Term Γ σ} (h : Equation Γ x y rules) (ρ : Subst Γ Δ) :
    Equation Δ (x.subst ρ) (y.subst ρ) rules := by
  cases h with
  | arithmetic a b e s =>
    rw [Pure.fill_subst, Pure.fill_subst]
    exact .arithmetic a b e _
  | recZero a f => exact .recZero (a.subst ρ) (f.subst ρ)
  | recStep a f n => exact .recStep (a.subst ρ) (f.subst ρ) (n.subst ρ)
  | beta b x =>
    rw [Term.inst_subst]
    exact .beta (b.subst (Subst.lift ρ)) (x.subst ρ)
  | eta f =>
    simp only [Term.subst, Term.wk_subst, Subst.lift]
    exact .eta (f.subst ρ)
  | K => exact .K _ _
  | S f g x => exact .S (f.subst ρ) (g.subst ρ) (x.subst ρ)

theorem up_subst (H : List (Form Γ)) (t : Ty) (ρ : Subst Γ Δ) :
    (up H t).map (fun q => q.subst (Subst.lift ρ)) =
      up (H.map (fun q => q.subst ρ)) t := by
  simp only [up, List.map_map, Function.comp_def, Form.wk_subst]

theorem Form.advance_subst (p : Form (N :: Γ)) (ρ : Subst Γ Δ) :
    (p.subst advance).subst (Subst.lift ρ) = (p.subst (Subst.lift ρ)).subst advance := by
  rw [subst_subst, subst_subst]
  congr 1
  funext _ v
  cases v with
  | zero => rfl
  | succ v =>
    change (ρ v).wk (τ := N) = (ρ v).wk.subst advance
    rw [Term.wk_eq_subst, Term.subst_subst]
    rfl

theorem Form.choose_subst (t : Ty) (p : Form (N :: t :: Γ)) (ρ : Subst Γ Δ) :
    (p.subst (choose t)).subst (Subst.lift (Subst.lift ρ)) =
      (p.subst (Subst.lift (Subst.lift ρ))).subst (choose t) := by
  rw [subst_subst, subst_subst]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero => rfl
  | .succ (.succ v) =>
    change ((ρ v).wk (τ := t ⇒ₜ N)).wk (τ := t) =
      ((ρ v).wk (τ := t)).wk.subst (choose t)
    simp only [Term.wk_eq_subst, Term.subst_subst]
    rfl

theorem choice_subst (t : Ty) (p : Form (N :: t :: Γ)) (ρ : Subst Γ Δ) :
    (choice t p).subst ρ = choice t (p.subst (Subst.lift (Subst.lift ρ))) := by
  simp only [choice, Form.subst, Form.choose_subst]

theorem Proof.subst (d : Proof full H p rules) (ρ : Subst Γ Δ) :
    Proof full (H.map (fun q => q.subst ρ)) (p.subst ρ) rules := by
  induction d generalizing Δ with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_, h, rfl⟩)
  | intro _ ih => exact .intro (ih ρ)
  | mp _ _ ih jh => exact .mp (ih ρ) (jh ρ)
  | classical _ ih => exact .classical (ih ρ)
  | conj _ _ ih jh => exact .conj (ih ρ) (jh ρ)
  | left _ ih => exact .left (ih ρ)
  | right _ ih => exact .right (ih ρ)
  | gen _ ih =>
    have d := ih (Subst.lift ρ)
    rw [up_subst] at d
    exact .gen d
  | spec x _ ih =>
    rw [Form.inst_subst]
    exact .spec (x.subst ρ) (ih ρ)
  | witness x _ ih =>
    have d := ih ρ
    rw [Form.inst_subst] at d
    exact .witness (x.subst ρ) d
  | obtain _ _ ih jh =>
    have d := jh (Subst.lift ρ)
    rw [List.map_cons, up_subst, Form.wk_subst] at d
    exact .obtain (ih ρ) d
  | refl x =>
    rw [Equal.subst]
    exact .refl _
  | replace p _ _ ih jh =>
    have a := ih ρ
    have b := jh ρ
    rw [Equal.subst] at a
    rw [Form.inst_subst] at b ⊢
    exact .replace (p.subst (Subst.lift ρ)) a b
  | defining he =>
    rw [Equal.subst]
    exact .defining (he.subst ρ)
  | nonzero x => exact .nonzero (x.subst ρ)
  | injective x y => exact .injective (x.subst ρ) (y.subst ρ)
  | induction p h _ _ ih jh =>
    have z := ih ρ
    have s := jh (Subst.lift ρ)
    rw [Form.inst_subst] at z
    rw [List.map_cons, up_subst, Form.advance_subst] at s
    exact .induction (p.subst (Subst.lift ρ)) (h.imp_right fun i => i.subst _) z s
  | ac p h b =>
    rw [choice_subst]
    exact .ac _ (h.subst _) (b.imp_right fun e => ⟨e.1, e.2.subst _⟩)

theorem Proof.wk (d : Proof full H p rules) (t : Ty) : Proof full (up H t) p.wk rules :=
  d.subst (fun v => .var (.succ v))

end Idempotent_Ultrafilters.Higher.Lambda
