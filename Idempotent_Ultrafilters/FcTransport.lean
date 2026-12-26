module

public import Idempotent_Ultrafilters.FcFusion

/-!
# Subitution of typed combinators in derivations

Subituting simultaneously into the hypotheses and conclusion of a derivation
preserves both the restricted and the unrestricted rules. The steps for
induction and numerical choice commute with substitution under their binders.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty

variable {rules : ArithmeticRules}

variable {Γ Δ : Ctx} {H : List (Form Γ)} {p : Form Γ} {full : Bool} {σ : Ty}

theorem QF.subst (h : QF p) (ρ : Sub Γ Δ) : QF (p.subst ρ) := by
  induction h with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

theorem Inductible.subst (h : Inductible p) (ρ : Sub Γ Δ) : Inductible (p.subst ρ) := by
  cases h with
  | matrix h => exact .matrix (h.subst ρ)
  | sigma h => exact .sigma (h.subst (lift ρ))

theorem Pure.fill_subst {k : ℕ} (q : Pure k) (s : ℕ → Term Γ N) (ρ : Sub Γ Δ) :
    (q.fill s).subst ρ = q.fill (fun i => (s i).subst ρ) := by
  induction q with
  | app k _ _ ih jh => exact congrArg₂ (Term.app 0 (low k)) ih jh
  | _ => rfl

theorem Equation.subst {x y : Term Γ σ} (h : Equation Γ x y rules) (ρ : Sub Γ Δ) :
    Equation Δ (x.subst ρ) (y.subst ρ) rules := by
  cases h with
  | arithmetic a b e s =>
    rw [Pure.fill_subst, Pure.fill_subst]
    exact .arithmetic a b e _
  | numeral i => exact .numeral i
  | gateZero b => exact .gateZero (b.subst ρ)
  | gateStep a b => exact .gateStep (a.subst ρ) (b.subst ρ)
  | bitZero => exact .bitZero
  | bitStep a => exact .bitStep (a.subst ρ)
  | recZero a f => exact .recZero (a.subst ρ) (f.subst ρ)
  | recStep a f n => exact .recStep (a.subst ρ) (f.subst ρ) (n.subst ρ)
  | const x y => exact .const (x.subst ρ) (y.subst ρ)
  | distribute f g n => exact .distribute (f.subst ρ) (g.subst ρ) (n.subst ρ)

theorem up_subst (H : List (Form Γ)) (t : Ty) (ρ : Sub Γ Δ) :
    (up H t).map (fun q => q.subst (lift ρ)) =
      up (H.map (fun q => q.subst ρ)) t := by
  simp only [up, List.map_map, Function.comp_def, Form.wk_subst]

theorem Form.advance_subst (p : Form (N :: Γ)) (ρ : Sub Γ Δ) :
    (p.subst advance).subst (lift ρ) = (p.subst (lift ρ)).subst advance := by
  rw [subst_subst, subst_subst]
  congr 1
  funext _ v
  cases v with
  | here => rfl
  | there v =>
    change (ρ v).wk (u := N) = (ρ v).wk.subst advance
    rw [Term.wk, Term.subst_subst]
    rfl

private theorem choose_there (n : ℕ) (v : Var Γ σ) :
    choose n v.there.there = .var v.there.there := by
  cases σ <;> rfl

theorem Form.choose_subst (n : ℕ) (p : Form (N :: low n :: Γ)) (ρ : Sub Γ Δ) :
    (p.subst (choose n)).subst (lift (lift ρ)) =
      (p.subst (lift (lift ρ))).subst (choose n) := by
  rw [subst_subst, subst_subst]
  congr 1
  funext _ v
  match v with
  | .here | .there .here => rfl
  | .there (.there v) =>
    rw [choose_there]
    change ((ρ v).wk (u := arr n N)).wk (u := low n) =
      ((ρ v).wk (u := low n)).wk.subst (choose n)
    simp only [Term.wk, Term.subst_subst]
    congr 1
    funext _ a
    exact (choose_there n a).symm

theorem choice_subst (n : ℕ) (p : Form (N :: low n :: Γ)) (ρ : Sub Γ Δ) :
    (choice n p).subst ρ = choice n (p.subst (lift (lift ρ))) := by
  simp only [choice, Form.subst, Form.choose_subst]

theorem Proof.subst (d : Proof full H p rules) (ρ : Sub Γ Δ) :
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
    have d := ih (lift ρ)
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
    have d := jh (lift ρ)
    rw [List.map_cons, up_subst, Form.wk_subst] at d
    exact .obtain (ih ρ) d
  | refl x => exact .refl (x.subst ρ)
  | replace p _ _ ih jh =>
    have a := ih ρ
    have b := jh ρ
    rw [Form.inst_subst] at b ⊢
    exact .replace (p.subst (lift ρ)) a b
  | ext _ ih =>
    have d := ih ρ
    simp only [Form.subst, Term.subst, Term.wk_subst, lift] at d
    exact .ext d
  | defining he =>
    exact .defining (he.subst ρ)
  | nonzero x => exact .nonzero (x.subst ρ)
  | injective x y => exact .injective (x.subst ρ) (y.subst ρ)
  | induction p h _ _ ih jh =>
    have z := ih ρ
    have s := jh (lift ρ)
    rw [Form.inst_subst] at z
    rw [List.map_cons, up_subst, Form.advance_subst] at s
    exact .induction (p.subst (lift ρ)) (h.imp_right fun i => i.subst _) z s
  | ac p h =>
    rw [choice_subst]
    exact .ac _ (h.imp_right fun e => e.subst _)

theorem Proof.wk (d : Proof full H p rules) (t : Ty) : Proof full (up H t) p.wk rules :=
  d.subst (fun v => .var (.there v))

end Idempotent_Ultrafilters.Higher.Fc
