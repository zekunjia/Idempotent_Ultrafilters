module

public import Idempotent_Ultrafilters.LambdaBareMaximum
public import Idempotent_Ultrafilters.ProgramEvaluated
public import Idempotent_Ultrafilters.ProgramIdentities
public import Idempotent_Ultrafilters.ProgramArithmeticOrder

/-! # Filter operations in the program interpretation

The comparisons below hold in every deciding chain. In particular the
tail beyond a bound consists of all sums of its successor with an
internal number, with no standardness restriction on the bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin Lambda.CoreSearch

variable {Γ : Ctx} {C : Chain .recursion} {e : Assignment C.tower Γ}

theorem expanded_unary (V : Vocabulary) {f : ℕ → ℕ} (d : Primrec f) (x : Term Γ N) :
    C.val e ((Term.app (.prim d) x).expand V.expansion) =
      (V.carrier C).unary d (C.val e (x.expand V.expansion)) :=
  V.expanded_value C e (fun _ => x) (.prim d (.var 0))

theorem expanded_binary (V : Vocabulary) {f : ℕ → ℕ → ℕ} (d : Primrec₂ f)
    (x y : Term Γ N) :
    C.val e ((Term.app (.app (.bin d) x) y).expand V.expansion) =
      (V.carrier C).binary d (C.val e (x.expand V.expansion)) (C.val e (y.expand V.expansion)) :=
  V.expanded_value C e (fun | 0 => x | _ => y) (.bin d (.var 0) (.var 1))

variable {V : Vocabulary} (k : V.Core)
include k

theorem expanded_bar (x : Term Γ R) :
    C.val e ((Lambda.bar x).expand V.expansion) =
      C.val e (opposite (x.expand V.expansion)) := by
  apply Chain.funext
  intro i
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  rw [Lambda.bar,Term.expand,Chain.val_lam,expanded_unary,(V.implements C).as_bar k,
    Term.expand,Term.expand,Term.expand_wk,opposite,Chain.val_lam,Chain.val_flip]
  generalize C.val (Assignment.cons a e) ((x.expand V.expansion).wk.app (.var .zero)) = j
  by_cases d : j = C.zero
  · rw [Chain.indicator,ite_eq_right (not_not.mpr d),d]; exact C.programs.bar_zero
  rw [Chain.indicator,ite_eq_left d]
  exact (C.programs_arithmetic.bar_iff _).mpr d

theorem expanded_sign (x : Term Γ R) :
    C.val e ((Lambda.sign x).expand V.expansion) =
      C.val e (opposite (opposite (x.expand V.expansion))) := by
  apply Chain.funext
  intro i
  rw [Chain.normalized]
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  rw [Lambda.sign,Term.expand,Chain.val_lam,expanded_unary,(V.implements C).as_sign k,
    Term.expand,Term.expand,Term.expand_wk,Chain.val_app,Chain.val_wk,Chain.val_var]
  change C.programs.sign (apply C (C.val e (x.expand V.expansion)) (embed C a)) = _
  generalize apply C (C.val e (x.expand V.expansion)) (embed C a) = j
  by_cases d : j = C.zero
  · rw [Chain.indicator,ite_eq_left d]
    exact (C.programs_arithmetic.sign_iff _).mpr d
  rw [Chain.indicator,ite_eq_right d]
  exact C.programs_arithmetic.sign_nonzero d

theorem expanded_cap (x y : Term Γ R) (i : C.Num) :
    apply C (C.val e ((Lambda.cap x y).expand V.expansion)) i = C.zero ↔
    apply C (C.val e (meet (x.expand V.expansion) (y.expand V.expansion))) i = C.zero := by
  rw [Chain.val_meet]
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  rw [Lambda.cap,Term.expand,Chain.val_lam,expanded_binary,(V.implements C).as_max k]
  simp only [Term.expand,Term.expand_wk,Chain.val_app,Chain.val_wk]
  exact C.programs_arithmetic.max_zero _ _

theorem expanded_greater (x y : Term Γ N) :
    C.Holds e ((greater x y).expand V.expansion) ↔
      ∃ m, C.plus (C.succ (C.val e (y.expand V.expansion))) m = C.val e (x.expand V.expansion) := by
  change C.Holds e ((Form.eq (.app (.app (.bin Primrec.nat_sub) x) y) .zero).expand
    V.expansion).neg ↔ _
  rw [Chain.holds_neg,Form.expand,Chain.holds_eq,expanded_binary,(V.implements C).as_sub k]
  exact (C.programs_arithmetic.succ_le _ _).symm.trans (C.programs_arithmetic.le_iff _ _)

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
