module

public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-!
# Expansion of derivations that do not use indexed equations

Throughout a derivation, the same symbols in terms and formulas are replaced
by the same closed terms. The arithmetic restriction matters in the defining
equation case: the indexed equation rule has no case at the recursion index.
The induction and choice restrictions, if imposed, are preserved.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable (L : Expansion) {Γ : Ctx} {σ τ : Ty}

theorem Subst.expand_single (x : Term Γ σ) :
    @Eq (Subst (σ::Γ) Γ) (expand L (single x)) (single (x.expand L)) := by
  funext _ v
  cases v <;> rfl

theorem Term.expand_inst (b : Term (σ::Γ) τ) (x : Term Γ σ) :
    ((b.inst x).expand L) = (b.expand L).inst (x.expand L) := by
  rw [inst, expand_subst, Subst.expand_single, inst]

theorem Form.expand_inst (p : Form (σ::Γ)) (x : Term Γ σ) :
    ((p.inst x).expand L) = (p.expand L).inst (x.expand L) := by
  rw [inst, expand_subst, Subst.expand_single, inst]

theorem Form.expand_wk (p : Form Γ) : (p.wk (τ := τ)).expand L = (p.expand L).wk :=
  p.expand_subst L _

theorem expand_up (H : List (Form Γ)) (t : Ty) :
    (up H t).map (Form.expand L) = up (H.map (Form.expand L)) t := by
  simp only [up, List.map_map, Function.comp_def, Form.expand_wk]

theorem Form.expand_advance (p : Form (N::Γ)) :
    ((p.subst advance).expand L) = (p.expand L).subst advance := by
  rw [expand_subst]
  congr 1
  funext _ v
  cases v <;> rfl

theorem expand_choice (t : Ty) (p : Form (N::t::Γ)) :
    ((choice t p).expand L) = choice t (p.expand L) := by
  have e : @Eq (Subst (N::t::Γ) (t::(t ⇒ₜ N)::Γ))
      (Subst.expand L (choose t)) (choose t) := by
    funext _ v
    match v with
    | .zero | .succ .zero | .succ (.succ _) => rfl
  simp only [choice, Form.expand, Form.expand_subst, e]

theorem Equal.expand (t : Ty) (x y : Term Γ t) :
    ((Equal t x y).expand L) = Equal t (x.expand L) (y.expand L) := by
  induction t generalizing Γ with
  | N => rfl
  | arr a b _ ih =>
    simp only [Equal, Form.expand, ih, Term.expand, Term.expand_wk]

theorem Equation.expand {x y : Term Γ σ} (d : Equation Γ x y .recursion) :
    Equation Γ (x.expand L) (y.expand L) .recursion := by
  cases d with
  | recZero a f => exact .recZero (a.expand L) (f.expand L)
  | recStep a f n => exact .recStep (a.expand L) (f.expand L) (n.expand L)
  | beta b x =>
    rw [Term.expand_inst]
    exact .beta (b.expand L) (x.expand L)
  | eta f =>
    simp only [Term.expand, Term.expand_wk]
    exact .eta (f.expand L)
  | K => exact .K _ _
  | S f g x => exact .S (f.expand L) (g.expand L) (x.expand L)

variable {H : List (Form Γ)} {p : Form Γ} {full : Bool}

private theorem expand_rec {rules : ArithmeticRules} (d : Proof full H p rules)
    (hr : rules = .recursion) : Proof full (H.map (Form.expand L)) (p.expand L) .recursion := by
  induction d with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_, h, rfl⟩)
  | intro _ ih => exact .intro (ih hr)
  | mp _ _ ih jh => exact .mp (ih hr) (jh hr)
  | classical _ ih => exact .classical (ih hr)
  | conj _ _ ih jh => exact .conj (ih hr) (jh hr)
  | left _ ih => exact .left (ih hr)
  | right _ ih => exact .right (ih hr)
  | gen _ ih =>
    have e := ih hr
    rw [expand_up] at e
    exact .gen e
  | spec x _ ih =>
    rw [Form.expand_inst]
    exact .spec (x.expand L) (ih hr)
  | witness x _ ih =>
    have e := ih hr
    rw [Form.expand_inst] at e
    exact .witness (x.expand L) e
  | obtain _ _ ih jh =>
    have e := jh hr
    rw [List.map_cons, expand_up, Form.expand_wk] at e
    exact .obtain (ih hr) e
  | refl x =>
    rw [Equal.expand]
    exact .refl _
  | replace p _ _ ih jh =>
    have a := ih hr
    have b := jh hr
    rw [Equal.expand] at a
    rw [Form.expand_inst] at b ⊢
    exact .replace (p.expand L) a b
  | defining e =>
    cases hr
    rw [Equal.expand]
    exact .defining (e.expand L)
  | nonzero x => exact .nonzero (x.expand L)
  | injective x y => exact .injective (x.expand L) (y.expand L)
  | induction p h _ _ ih jh =>
    have z := ih hr
    have s := jh hr
    rw [Form.expand_inst] at z
    rw [List.map_cons, expand_up, Form.expand_advance] at s
    exact .induction (p.expand L) (h.imp_right (QF.expand L)) z s
  | ac p h b =>
    rw [expand_choice]
    exact .ac (p.expand L) (h.expand L) (b.imp_right fun e => ⟨e.1, (e.2.expand L)⟩)

theorem Proof.expand (d : Proof full H p .recursion) :
    Proof full (H.map (Form.expand L)) (p.expand L) .recursion :=
  expand_rec L d rfl

end Idempotent_Ultrafilters.Higher.Lambda
