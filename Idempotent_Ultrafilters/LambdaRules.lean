module

public import Idempotent_Ultrafilters.LambdaProof
public import Idempotent_Ultrafilters.LambdaFormFusion

/-!
# Structural and equational rules for the finite-type calculus

These derivations apply to the restricted and the full calculus.
Application respects equality in both arguments at every finite type.
Numerical equality has explicit specializations for use with equations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {rules : ArithmeticRules}

variable {Γ Δ : Ctx} {H L : List (Form Γ)} {p q : Form Γ} {full : Bool}
    {σ τ : Ty} {a b c : Term Γ σ} {x y z : Term Γ N}

theorem under {p : Form Γ} (h : H ⊆ L) : (p::H) ⊆ (p::L) :=
  List.cons_subset_cons _ h

theorem raised (h : H ⊆ L) (t : Ty) : up H t ⊆ up L t :=
  List.map_subset _ h

theorem Proof.mono (d : Proof full H p rules) (i : H ⊆ L) : Proof full L p rules := by
  induction d with
  | hyp h => exact .hyp (i h)
  | intro _ ih => exact .intro (ih (under i))
  | mp _ _ ih jh => exact .mp (ih i) (jh i)
  | classical _ ih => exact .classical (ih (under i))
  | conj _ _ ih jh => exact .conj (ih i) (jh i)
  | left _ ih => exact .left (ih i)
  | right _ ih => exact .right (ih i)
  | gen _ ih => exact .gen (ih (raised i _))
  | spec x _ ih => exact .spec x (ih i)
  | witness x _ ih => exact .witness x (ih i)
  | obtain _ _ ih jh => exact .obtain (ih i) (jh (under (raised i _)))
  | refl x => exact .refl x
  | replace p _ _ ih jh => exact .replace p (ih i) (jh i)
  | defining he => exact .defining he
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p h _ _ ih jh => exact .induction p h (ih i) (jh (under (raised i _)))
  | ac p h b => exact .ac p h b

theorem Proof.add (d : Proof full H p rules) {q : Form Γ} :
    Proof full (q::H) p rules := d.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem first : Proof full (p::H) p rules := .hyp (List.mem_cons_self ..)

theorem explode (d : Proof full H .bot rules) : Proof full H p rules := .classical d.add

theorem split (p : Form Γ) (yes : Proof full (p::H) q rules) (no : Proof full (p.neg::H) q rules) :
    Proof full H q rules := by
  apply Proof.classical
  have hp : Proof full (q.neg::H) p.neg rules :=
    .intro (.mp (Proof.add first) (.mp ((Proof.intro yes).add.add) first))
  exact .mp first (.mp (Proof.intro no).add hp)

theorem Equal.subst (a b : Term Γ σ) (ρ : Subst Γ Δ) :
    (Equal σ a b).subst ρ = Equal σ (a.subst ρ) (b.subst ρ) := by
  induction σ generalizing Γ Δ with
  | N => rfl
  | arr σ τ _ ih =>
    rw [Equal,Form.subst,ih,Equal]
    simp only [Term.subst,Term.wk_subst,Subst.lift]

theorem Equal.inst (a b : Term (τ :: Γ) σ) (t : Term Γ τ) :
    (Equal σ a b).inst t = Equal σ (a.inst t) (b.inst t) :=
  Equal.subst a b (Subst.single t)

theorem Proof.extSym (d : Proof full H (Equal σ a b) rules) : Proof full H (Equal σ b a) rules := by
  have h := Proof.replace (Equal σ (.var .zero) a.wk) d
  rw [Equal.inst,Equal.inst,Term.drop_wk,Term.drop_wk] at h
  exact h (.refl _)

theorem Proof.extTrans (d : Proof full H (Equal σ a b) rules) (g : Proof full H (Equal σ b c) rules) :
    Proof full H (Equal σ a c) rules := by
  have h := Proof.replace (Equal σ a.wk (.var .zero)) g
  rw [Equal.inst,Equal.inst,Term.drop_wk,Term.drop_wk] at h
  exact h d

theorem Proof.extArg (d : Proof full H (Equal σ a b) rules) (f : Term Γ (σ ⇒ₜ τ)) :
    Proof full H (Equal τ (f.app a) (f.app b)) rules := by
  have h := Proof.replace (Equal τ (f.app a).wk (f.wk.app (.var .zero))) d
  rw [Equal.inst,Equal.inst,Term.app_inst,Term.app_inst,Term.drop_wk,Term.drop_wk,
    Term.drop_wk,Term.drop_wk] at h
  exact h (.refl _)

theorem Proof.fn {f g : Term Γ (σ ⇒ₜ τ)}
    (h : Proof full H (Equal (σ ⇒ₜ τ) f g) rules) (a : Term Γ σ) :
    Proof full H (Equal τ (f.app a) (g.app a)) rules := by
  rw [Equal] at h
  have d := h.spec a
  rw [Equal.inst,Term.app_inst,Term.app_inst,Term.drop_wk,Term.drop_wk] at d
  exact d

theorem Proof.eqRefl (x : Term Γ N) : Proof full H (.eq x x) rules := .refl x

theorem Proof.sym (d : Proof full H (.eq x y) rules) : Proof full H (.eq y x) rules :=
  Proof.extSym (a := x) (b := y) d

theorem Proof.trans (d : Proof full H (.eq x y) rules) (g : Proof full H (.eq y z) rules) :
    Proof full H (.eq x z) rules :=
  Proof.extTrans (a := x) (b := y) (c := z) d g

theorem Proof.arg (d : Proof full H (.eq x y) rules) (f : Term Γ R) :
    Proof full H (.eq (f.app x) (f.app y)) rules :=
  Proof.extArg (a := x) (b := y) d f

end Idempotent_Ultrafilters.Higher.Lambda
