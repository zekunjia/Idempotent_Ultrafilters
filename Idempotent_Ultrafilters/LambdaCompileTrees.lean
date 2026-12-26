module

public import Idempotent_Ultrafilters.LambdaLabelLeaves
public import Idempotent_Ultrafilters.LambdaLowTransfer
public import Idempotent_Ultrafilters.LambdaLowCore
public import Idempotent_Ultrafilters.LambdaLowSentences

/-!
# Compiling arithmetic into a fixed-height evaluation in the typed calculi

The label body has only numerical variables, primitive recursive operations
and reads of parameter reals. Its argument is the address, not the queried
real. Correctness is proved without any satisfaction or jump assumptions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {p : Form (R::Γ)}

namespace TreeCode

open Chain PRCode.Vocabulary

private theorem or_expand (u v : Form Γ) :
    (u.or v).expand language = (u.expand language).or (v.expand language) := rfl

private theorem neg_expand (u : Form Γ) :
    u.neg.expand language = (u.expand language).neg := rfl

private theorem iff_expand (u v : Form Γ) :
    (u.iff v).expand language = (u.expand language).iff (v.expand language) := rfl

/-- Direct unrolling at a standard height requires no internal table. -/
theorem evaluate_iff {C : Chain .recursion} {e : Assignment C.tower Γ}
    (k : ℕ) (c x : Var Γ R) (t : Term Γ N) :
    C.Holds e ((evalAt k c x t).expand language) ↔
      Eval C (C.val e (.var x)) (apply C (C.val e (.var c))) k (C.val e (t.expand language)) := by
  induction k generalizing Γ with
  | zero => exact expanded_leaf x (.app (.var c) t)
  | succ k ih =>
    have child (i : Thread C.tower N) :
        C.Holds (Assignment.cons i e) ((evalAt k c.succ x.succ (FixedTree.nextAt t)).expand language) ↔
          Eval C (C.val e (.var x)) (apply C (C.val e (.var c))) k
            (step C (C.val e (t.expand language)) (embed C i)) := by
      rw [ih,FixedTree.nextAt,expanded_binary,Term.expand_wk,val_wk]
      rfl
    rw [evalAt,or_expand,holds_or]
    simp only [Form.expand,neg_expand,holds_and,holds_neg,holds_eq,holds_ex,holds_all]
    rw [Eval,(embed_surjective C N).exists,(embed_surjective C N).forall]
    exact or_congr (and_congr Iff.rfl (exists_congr child))
      (and_congr Iff.rfl (forall_congr' child))

def statement (p : Form (R::Γ)) (k : ℕ) (c : Term Γ R) : Form Γ :=
  .all R (.imp (isSet (.var .zero)) (((evalAt k .zero (.succ .zero) .zero).inst c.wk).iff p))

/-- Original parameter assignments need not be the chosen representatives. -/
theorem statement_of_code {k : ℕ} {c : NumFn (N::Γ)} {t : Term (N::Γ) N}
    (label : ∀ C : Chain .recursion, ∀ v : Args C (N::Γ), C.val (assign C v) (t.expand language) = c C v)
    (h : ∀ C : Chain .recursion, ∀ v : Args C Γ, ∀ X : Elem C R, C.labelsFrame.Bits X →
      (Eval C X (fun j => c C (v,j)) k C.zero ↔ C.Holds (assign C (Γ := R::Γ) (v,X)) (p.expand language))) :
    Bare [] ((statement p k t.lam).expand language) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  have d : ∀ {σ} (v : Var Γ σ), embed C (e v) = embed C (assign C (tuple C e) v) :=
    fun v => ((embed_assign C _ v).trans (coord_tuple C e v)).symm
  apply (holds_congr d _).mpr
  let a := tuple C e
  change C.Holds (assign C a) _
  rw [statement,Form.expand,holds_all]
  intro x
  rw [Form.expand,holds_imp,expanded_set,iff_expand,holds_iff,Form.expand_inst,holds_inst,
    evaluate_iff,Term.expand_wk]
  change C.labelsFrame.Bits (embed C x) →
    (Eval C (embed C x) (apply C (C.val (Assignment.cons x (assign C a)) (t.expand language).lam.wk))
      k C.zero ↔ C.Holds (Assignment.cons x (assign C a)) (p.expand language))
  have code : apply C (C.val (assign C a) (t.expand language).lam) = fun j => c C (a,j) := by
    funext j
    exact (congrArg (apply C (C.val (assign C a) (t.expand language).lam)) (embed_repr C j)).symm.trans
      ((val_lam (t.expand language) (repr C j)).trans (label C (a,j)))
  rw [val_wk,code]
  intro hx
  refine (h C a _ hx).trans ?_
  exact holds_congr (cons_congr (fun _ => rfl) (embed_repr C _)) (p.expand language)

theorem statement_local (hp : Arithmetic p) (k : ℕ) (c : Term Γ R) :
    Low.LocalForm (statement p k c) := by
  have ev : Arithmetic (evalAt (Γ := R::R::Γ) k .zero (.succ .zero) .zero) :=
    evalAt_arithmetic _ _ _ .zero
  exact ⟨.inr (.inl rfl),⟨.inl rfl,trivial⟩,
    Low.LocalForm.iff ((Low.arithmetic_local ev).subst _) (Low.arithmetic_local hp)⟩

end TreeCode

/-- The compiler works uniformly for any finite list of parameters. -/
theorem Arithmetic.compile (hp : Arithmetic p) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, ArTerm t ∧
      Bare [] ((TreeCode.statement p k t.lam).expand TreeCode.language) := by
  obtain ⟨k,⟨_,⟨t,r,u⟩,h⟩,_⟩ := TreeCode.formula hp TreeCode.input
  exact ⟨k,t,r,TreeCode.statement_of_code u h⟩

theorem Arithmetic.compile_low (hp : Arithmetic p) (ctx : ∀ σ ∈ Γ, Small σ) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, ArTerm t ∧
      Low.Derive .recursion [] ((TreeCode.statement p k t.lam).expand TreeCode.language) := by
  obtain ⟨k,t,d,h⟩ := hp.compile
  exact ⟨k,t,d,Low.conserve ctx (by simp) ((TreeCode.statement_local hp k _).expand _) h⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
