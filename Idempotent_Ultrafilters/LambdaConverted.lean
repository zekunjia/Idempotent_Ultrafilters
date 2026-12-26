module

public import Idempotent_Ultrafilters.LambdaStrictNormalize
public import Idempotent_Ultrafilters.LambdaRecursiveExpand
public import Idempotent_Ultrafilters.LambdaStrictMeaning

/-! # Rewriting of formula matrices by numerical derivations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

theorem Proof.testIff {x y z t : Term Γ N} {rules : ArithmeticRules}
    (h : Proof false [] (.eq x y) rules) (d : Proof false [] (.eq z t) rules) :
    Proof false [] ((Form.eq x z).iff (.eq y t)) rules :=
  .conj (.intro ((Proof.add h.sym).trans (Proof.trans first d.add)))
    (.intro (h.add.trans (Proof.trans first d.sym.add)))

theorem Proof.allIff {p q : Form (σ::Γ)} {rules : ArithmeticRules}
    (a : Proof false [] (p.iff q) rules) :
    Proof false [] ((Form.all σ p).iff (.all σ q)) rules := by
  have z := (Proof.exIff (H := []) a.negIff).negIff
  have h : Proof false [] ((Form.ex σ p.neg).neg.iff (.all σ p)) rules := Proof.notEx
  exact (Proof.conj h.right h.left).chain (z.chain Proof.notEx)

namespace Strict

def SmallCtx (Γ : Ctx) := ∀ σ ∈ Γ, Small σ

theorem SmallCtx.cons (c : SmallCtx Γ) (s : Small σ) : SmallCtx (σ::Γ) := by
  intro τ h
  rcases List.mem_cons.mp h with rfl|m
  · exact s
  exact c _ m

theorem converted
    (c : SmallCtx Γ) {p : Form Γ} (l : Low.LocalForm p) (a : p.Unindexed) :
    Bare [] (p.iff (translate p)) := by
  induction p with
  | eq x y => exact (reduce_proof c x a.1).testIff (reduce_proof c y a.2)
  | bot => exact .conj (.intro first) (.intro first)
  | imp _ _ ih jh => exact (ih c l.1 a.1).impIff (jh c l.2 a.2)
  | and _ _ ih jh => exact (ih c l.1 a.1).andIff (jh c l.2 a.2)
  | all _ _ ih =>
    rw [Low.LocalForm] at l
    rw [translate,ite_eq_left l.1]
    exact (ih (c.cons l.1) l.2 a).allIff
  | ex _ _ ih =>
    rw [Low.LocalForm] at l
    rw [translate,ite_eq_left l.1]
    exact Proof.exIff (ih (c.cons l.1) l.2 a)

end Strict

end Idempotent_Ultrafilters.Higher.Lambda
