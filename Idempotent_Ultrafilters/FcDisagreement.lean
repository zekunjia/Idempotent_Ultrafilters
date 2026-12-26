module

public import Idempotent_Ultrafilters.FcFrame
public import Idempotent_Ultrafilters.LambdaRegions

/-! # Disagreement on a binary sequence in a combinator chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Ty

variable {Γ : Ctx}

def disagreement (u : Term Γ F) (p : Form (R :: Γ)) : Form Γ :=
  .ex R (.and (bit (.var .here)) ((mem u.wk (.var .here)).iff p).neg)

namespace Chain

section

variable {rules : ArithmeticRules} {C : Chain rules} (e : Assignment C.tower Γ)

theorem holds_isZero (x : Term Γ N) : C.Holds e (isZero x) ↔ C.val e x = C.zero :=
  holds_eq

theorem holds_mem (u : Term Γ F) (x : Term Γ R) :
    C.Holds e (mem u x) ↔ apply C 1 N (C.val e u) (C.val e x) = C.zero :=
  holds_isZero e (u.atFun x)

theorem holds_bit_raw (x : Term Γ R) : C.Holds e (bit x) ↔
    ∀ j : C.Num, C.binary Primrec.nat_sub (apply C 0 N (C.val e x) j)
      (C.succ C.zero) = C.zero := by
  rw [bit, holds_all]
  rw [(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_isZero]
  change C.binary Primrec.nat_sub
    (apply C 0 N (C.val (σ := R) (Assignment.cons i e) x.wk) (embed C i)) (C.numeral 1) = C.zero ↔ _
  rw [val_wk (e := e) x i, C.numeral_succ 0]
  rfl

theorem Framed.holds_bit {indexed : Bool} (d : C.Framed indexed)
    (e : Assignment C.tower Γ) (x : Term Γ R) : C.Holds e (bit x) ↔ d.model.Bits (C.val e x) :=
  holds_bit_raw e x

end

theorem holds_bit {C : Chain} (e : Assignment C.tower Γ) (x : Term Γ R) :
    C.Holds e (bit x) ↔ C.frame.Bits (C.val e x) := holds_bit_raw e x

end Chain

/-- Using representatives allows the tested formula to be arbitrary, without
a restriction on the sorts over which its own quantifiers range. -/
theorem Chain.Framed.holds_disagreement {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (e : Assignment C.tower Γ) (u : Term Γ F)
    (p : Form (R :: Γ)) :
    C.Holds e (disagreement u p) ↔ ∃ x : Thread C.tower R, d.model.Bits (embed C x) ∧
      ¬ (apply C 1 N (C.val e u) (embed C x) = C.zero ↔ C.Holds (Assignment.cons x e) p) := by
  rw [disagreement, Chain.holds_ex]
  apply exists_congr
  intro x
  rw [Chain.holds_and, d.holds_bit, Chain.holds_neg, Chain.holds_iff, Chain.holds_mem,
    Chain.val_wk]
  rfl

theorem holds_disagreement {C : Chain} (e : Assignment C.tower Γ) (u : Term Γ F)
    (p : Form (R :: Γ)) :
    C.Holds e (disagreement u p) ↔ ∃ x : Thread C.tower R, C.frame.Bits (embed C x) ∧
      ¬ (apply C 1 N (C.val e u) (embed C x) = C.zero ↔ C.Holds (Assignment.cons x e) p) :=
  C.indexedFrame.holds_disagreement e u p

end Idempotent_Ultrafilters.Higher.Fc.Henkin
