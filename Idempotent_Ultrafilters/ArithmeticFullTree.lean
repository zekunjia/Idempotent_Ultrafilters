module

public import Idempotent_Ultrafilters.ArithmeticFullExpansion
public import Idempotent_Ultrafilters.ArithmeticFullSound
public import Idempotent_Ultrafilters.ArithmeticModulus
public import Idempotent_Ultrafilters.LambdaLabelResults

/-! # Tree evaluation over arbitrary real parameters and binary inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

open FixedTree

variable {Γ : Ctx}

private theorem gt (s t : Term Γ N) (γ : Env Γ) :
    holds (greater s t) γ ↔ Nat.lt (eval t γ) (eval s γ) :=
  (not_congr Nat.sub_eq_zero_iff_le).trans not_le

theorem word (x : Var Γ R) (s : Term Γ N) (γ : Env Γ) :
    holds (wordAt x s) γ ↔ matchesWord (γ x) (eval s γ) := by
  erw [wordAt,holds,matchesWord]
  apply forall_congr'
  intro i
  erw [holds,gt,holds]
  simp only [eval,eval_wk,cons]
  rfl

theorem leaf (x : Var Γ R) (s : Term Γ N) (γ : Env Γ) :
    holds (leafAt x s) γ ↔ matchesLeaf (γ x) (eval s γ) := by
  erw [leafAt,holds,matchesLeaf]
  apply exists_congr
  intro i
  erw [holds,gt,word]
  simp only [eval,eval_wk,cons]
  rfl

private theorem disj (p q : Form Γ) (γ : Env Γ) :
    holds (p.or q) γ ↔ holds p γ ∨ holds q γ := by
  change (¬ holds p γ → holds q γ) ↔ _
  tauto

theorem unroll (k : ℕ) (c x : Var Γ R) (t : Term Γ N) (γ : Env Γ) :
    holds (evalAt k c x t) γ ↔ evaluate k (γ c) (γ x) (eval t γ) := by
  induction k generalizing Γ with
  | zero => exact leaf x (.app (.var c) t) γ
  | succ k ih =>
    have e (i : Full N) : holds (evalAt k c.succ x.succ (nextAt t)) (cons γ i) ↔
        evaluate k (γ c) (γ x) (child (eval t γ) i) := by
      erw [ih,nextAt]
      simp only [eval,eval_wk,cons]
    erw [evalAt,disj,evaluate,Internal.FiniteTree.node]
    exact or_congr (and_congr Iff.rfl (exists_congr e))
      (and_congr Iff.rfl (forall_congr' e))

/-- No membership in an arithmetic real sort is required of the parameters
or the input. Only the distinguished input must be binary. -/
theorem tree_sound {p : Form (R::Γ)} {k : ℕ} {c : Term Γ R} {L : Expansion}
    (d : Bare [] ((TreeCode.statement p k c).expand L)) (γ : Env Γ)
    (x : ℕ → ℕ) (b : ∀ i, x i ≤ 1) :
    evaluate k (eval c γ) x 0 ↔ holds p (cons (σ := R) γ x) := by
  have a := (holds_expand L _ γ).mp (sound d γ (fun _ m => (List.not_mem_nil m).elim))
  have w : holds (isSet (.var .zero)) (cons (σ := R) γ x) :=
    fun i => Nat.sub_eq_zero_of_le (b i)
  have q := a x w
  let v : Form (R::R::Γ) := evalAt k .zero (.succ .zero) .zero
  have e : holds (v.inst c.wk) (cons (σ := R) γ x) ↔ evaluate k (eval c γ) x 0 := by
    erw [holds_inst,eval_wk]
    exact unroll k .zero (.succ .zero) .zero _
  exact e.symm.trans (iff_iff_implies_and_implies.mpr q)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
