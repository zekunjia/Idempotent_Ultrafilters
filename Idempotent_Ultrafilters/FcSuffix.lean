module

public import Idempotent_Ultrafilters.FcFusion

/-!
# Embeddings of combinator contexts

The new variables all precede the original context. Composition of
the corresponding substitutions is therefore iterated weakening.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

inductive Suffix : Ctx → Ctx → Type
  | refl {Γ} : Suffix Γ Γ
  | add {Γ Δ} (i : Suffix Γ Δ) (t : Ty) : Suffix Γ (t :: Δ)

namespace Suffix

variable {Γ Δ Θ : Ctx} {σ : Ty}

theorem length_le (i : Suffix Γ Δ) : Γ.length ≤ Δ.length := by
  induction i with
  | refl => exact le_rfl
  | add _ _ ih => exact Nat.le.step ih

instance : Subsingleton (Suffix Γ Δ) where
  allEq i j := by
    induction i with
    | refl =>
      cases j with
      | refl => rfl
      | add k _ => exact (Nat.not_succ_le_self _ k.length_le).elim
    | add i t ih =>
      cases j with
      | refl => exact (Nat.not_succ_le_self _ i.length_le).elim
      | add k _ => exact congrArg (fun u => u.add t) (ih k)

def sub : {Γ Δ : Ctx} → Suffix Γ Δ → Sub Γ Δ
  | _, _, .refl => Term.var
  | _, _, .add i _ => fun v => (i.sub v).wk

def trans (i : Suffix Γ Δ) : {Θ : Ctx} → Suffix Δ Θ → Suffix Γ Θ
  | _, .refl => i
  | _, .add j t => (i.trans j).add t

theorem sub_trans (i : Suffix Γ Δ) (j : Suffix Δ Θ) (v : Var Γ σ) :
    (i.trans j).sub v = (i.sub v).subst j.sub := by
  induction j with
  | refl => simp only [trans,sub,Term.subst_id]
  | add j t ih =>
    change ((i.trans j).sub v).wk = (i.sub v).subst (fun w => (j.sub w).wk (u := t))
    rw [ih,Term.subst_wk]

private theorem sub_eq (i : Suffix Γ Δ) (j : Suffix Δ Θ) :
    (fun {t} (v : Var Γ t) => (i.sub v).subst j.sub) = @sub Γ Θ (i.trans j) := by
  funext _ v
  exact (i.sub_trans j v).symm

theorem form_trans (i : Suffix Γ Δ) (j : Suffix Δ Θ) (p : Form Γ) :
    (p.subst i.sub).subst j.sub = p.subst (i.trans j).sub := by
  rw [Form.subst_subst,sub_eq]

theorem term_trans (i : Suffix Γ Δ) (j : Suffix Δ Θ) (p : Term Γ σ) :
    (p.subst i.sub).subst j.sub = p.subst (i.trans j).sub := by
  rw [Term.subst_subst,sub_eq]

end Suffix

end Idempotent_Ultrafilters.Higher.Fc.Henkin
