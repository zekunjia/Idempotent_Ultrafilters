module

public import Idempotent_Ultrafilters.LambdaSKSoundLegal
public import Idempotent_Ultrafilters.LambdaSKBracket
public import Idempotent_Ultrafilters.LambdaConverted

/-!
# Admissibility of combinatory deduction in the recursion-only calculus

The successor constant is interpreted by its numerical abstraction. The
induction step requires a change of the substituted term, performed by
numerical replacement rather than any additional arithmetic law.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ : Ctx} {p q : Form Γ} {H K : List (Form Γ)}

theorem EqForm.proof (e : EqForm p q) : Bare [] (p.iff q) := by
  induction e with
  | eq a b => exact Proof.testIff a.proof b.proof
  | bot => exact .conj (.intro first) (.intro first)
  | imp _ _ ih jh => exact ih.impIff jh
  | and _ _ ih jh => exact ih.andIff jh
  | all _ ih => exact ih.allIff
  | ex _ ih => exact Proof.exIff ih

private theorem context_change (e : List.Forall₂ EqForm H K) (d : Bare H p) : Bare K p := by
  induction e generalizing p with
  | nil => exact d
  | cons a _ ih =>
    exact .mp (ih (Proof.intro d)).add (.mp (a.proof.right.mono (List.nil_subset _)) first)

private theorem successor (x : Term Γ N) : Bare H (.eq (Term.suc.app x) x.succ) :=
  .defining (.beta (.succ (.var .zero)) x)

private theorem step {p : Form (N::Γ)} {H : List (Form (N::Γ))}
    (d : Bare H (p.subst advance)) : Bare H (p.subst Lambda.advance) := by
  let r : Subst Γ (N::Γ) := fun v => .var (.succ v)
  have h := Proof.replace (p.subst (Subst.lift r))
    (successor (H := H) (.var .zero))
  rw [Form.inst,Form.inst,Form.subst_subst,Form.subst_subst] at h
  have e : @Eq (Subst (N::Γ) (N::Γ))
      (fun v => (Subst.lift (τ := N) r v).subst (Subst.single (Term.suc.app (.var .zero)))) advance := by
    funext _ v
    cases v <;> rfl
  have f : @Eq (Subst (N::Γ) (N::Γ))
      (fun v => (Subst.lift (τ := N) r v).subst (Subst.single (.succ (.var .zero)))) Lambda.advance := by
    funext _ v
    cases v <;> rfl
  rw [e,f] at h
  exact h d

theorem Derive.toBare (d : Derive H p) : Bare H p := by
  induction d with
  | hyp a _ => exact .hyp a
  | intro _ _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen _ ih => exact .gen ih
  | spec x _ _ ih => exact .spec x ih
  | witness x _ _ _ ih => exact .witness x ih
  | obtain _ _ _ ih jh => exact .obtain ih jh
  | refl x _ => exact .refl x
  | replace r _ _ _ _ _ ih jh => exact .replace r ih jh
  | conv e => exact e.proof.mono (List.nil_subset _)
  | convert _ e ih => exact .mp (e.proof.left.mono (List.nil_subset _)) ih
  | context _ e ih => exact context_change e ih
  | nonzero x _ => exact .intro (.mp (.nonzero x) ((successor x).sym.trans first))
  | injective x y _ _ =>
    exact .intro (.mp (.injective x y)
      ((successor x).sym.trans (Proof.trans first (successor y))))
  | induction a h _ _ _ ih jh => exact .induction a (.inr h) ih (step jh)
  | ac a h _ => exact .ac a h.numerical (.inr ⟨rfl,h⟩)

end Idempotent_Ultrafilters.Higher.Lambda.SK
