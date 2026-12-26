module

public import Idempotent_Ultrafilters.LambdaBareReadBase
public import Idempotent_Ultrafilters.LambdaFirstOrder
public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-!
# Locality of expanded first-order terms

In a deciding chain we need only that each expanded primitive denotes a
fixed internal function. No arithmetic identities for its interpretation
are assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {C : Chain .recursion}

theorem Chain.val_inject {σ : Ty} (e : Assignment C.tower Γ) (t : Term [] σ) :
    C.val e (Term.inject Γ t) = C.val C.emptyAssignment t := by
  apply (embed_eq C).mpr
  refine Filter.Eventually.of_forall fun n => ?_
  change C.At n (Equal σ ((Term.inject Γ t).subst (e.atStage n))
    (t.subst (Assignment.atStage C.emptyAssignment n)))
  have eq : (Term.inject Γ t).subst (e.atStage n) =
      t.subst (Assignment.atStage C.emptyAssignment n) := by
    rw [Term.inject,Term.rename_subst]
    congr 1
    funext _ v
    nomatch v
  rw [eq]
  exact .refl _

theorem ReadEnv.term [C.Selects] {e : C.Num → Elem C R → Assignment C.tower Γ}
    (h : ReadEnv C e) {t : Term Γ N} (ht : ArTerm t) (L : Expansion := defaultExpansion) :
    LocallyRead C fun i x => C.val (e i x) (t.expand L) := by
  induction ht with
  | var v => exact h.num v
  | zero => exact .const C.zero
  | succ t ih =>
    exact ih.succ.congr fun _ _ => (Chain.val_succ _).symm
  | prim hf _ ih =>
    apply (ih.unary (C.val C.emptyAssignment (L.unary hf).val)).congr
    intro i x
    rw [Term.expand,Term.expand,Chain.val_app,Chain.val_inject]
  | bin hf _ _ ih jh =>
    apply (ih.binary jh (C.val C.emptyAssignment (L.binary hf).val)).congr
    intro i x
    rw [Term.expand,Term.expand,Term.expand,Chain.val_app,Chain.val_app,Chain.val_inject]
  | read v _ ih =>
    rcases h.real v with d|⟨y,d⟩
    · exact ih.query.congr fun i x => congrArg (fun a => apply C a _) (d i x).symm
    exact (ih.unary y).congr fun i x => congrArg (fun a => apply C a _) (d i x).symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
