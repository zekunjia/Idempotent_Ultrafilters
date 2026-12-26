module

public import Idempotent_Ultrafilters.LambdaStrictLogicContext
public import Idempotent_Ultrafilters.LambdaStrictEquations
public import Idempotent_Ultrafilters.LambdaLowTransfer
public import Idempotent_Ultrafilters.LambdaLogic

/-! # Admission of strict proofs in recursion-only arithmetic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ : Ctx} {H : List (Form Γ)} {p q : Form Γ}

theorem EqForm.toLocal (e : EqForm p q) : Low.LocalForm p := by
  induction e with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩
  | all s _ ih | ex s _ ih => exact ⟨s,ih⟩

theorem EqForm.proof (e : EqForm p q) : Bare [] (p.iff q) := by
  induction e with
  | eq a b =>
    have l := a.proof
    have r := b.proof
    exact .conj (.intro ((Proof.add l.sym).trans (Proof.trans first r.add)))
      (.intro (l.add.trans (Proof.trans first r.sym.add)))
  | bot => exact .conj (.intro first) (.intro first)
  | imp _ _ ih jh => exact ih.impIff jh
  | and _ _ ih jh => exact ih.andIff jh
  | @all Γ t _ a b _ ih =>
    have ne : Bare (Γ := Γ) [] ((Form.ex t a.neg).neg.iff (Form.ex t b.neg).neg) :=
      (Proof.exIff (H := []) ih.negIff).negIff
    have h : Bare (Γ := Γ) [] ((Form.ex t a.neg).neg.iff (.all t a)) := Proof.notEx
    exact (Proof.conj h.right h.left).chain (ne.chain Proof.notEx)
  | ex _ _ ih => exact Proof.exIff ih

theorem Derive.toBare (d : Derive H p) : Bare H p := by
  induction d with
  | hyp a _ => exact .hyp a
  | intro _ _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen _ _ ih => exact .gen ih
  | spec _ x _ _ ih => exact .spec x ih
  | witness _ x _ _ _ ih => exact .witness x ih
  | obtain _ _ _ ih jh => exact .obtain ih jh
  | refl x _ => exact .eqRefl x
  | replace _ r _ _ _ _ _ ih jh => exact .replace r ih jh
  | conv e => exact e.proof.mono (List.nil_subset _)
  | convert _ e ih => exact .mp (e.proof.left.mono (List.nil_subset _)) ih
  | nonzero x _ => exact .nonzero x
  | injective x y _ _ => exact .injective x y
  | induction a h _ _ _ ih jh => exact .induction a (.inr h) ih jh
  | ac a h _ => exact .ac a h.numerical (.inr ⟨rfl,h⟩)

theorem Derive.toLow (d : Derive H p) (ctx : ∀ σ ∈ Γ, Small σ)
    (lh : ∀ q ∈ H, Legal q) (lp : Legal p) : Low.Derive .recursion H p :=
  Low.conserve ctx (fun q h => (lh q h).toLocal) lp.toLocal d.toBare

end Idempotent_Ultrafilters.Higher.Lambda.Strict
