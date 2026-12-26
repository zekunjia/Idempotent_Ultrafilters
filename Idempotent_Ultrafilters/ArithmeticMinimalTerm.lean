module

public import Idempotent_Ultrafilters.LambdaBareBinary
public import Idempotent_Ultrafilters.LambdaBareMaximum
public import Idempotent_Ultrafilters.ProgramArithmeticHistory
public import Idempotent_Ultrafilters.ProgramVectorCurry
public import Idempotent_Ultrafilters.LambdaRecursiveProof

/-! # Binary term witnesses with no comparison parameter

The numerical compiler permits a variable for testing equality of two
numbers. Here a closed recursion program supplies that test. Specializing
the proof before any existential introduction keeps the witness itself in
the original context, including under the numerical binder.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Henkin Search CoreSearch

variable {Γ : Ctx} {H : List (Form Γ)} {m : Var Γ F}

/-- The two arguments of the numerical comparison are the first two
entries of the input real. -/
def compareTerm : Term Γ F :=
  let f : Term (R::Γ) R := .var .zero
  .lam (PRCode.equal.call (PRCode.v2 (f.app .zero) (f.app one)))

theorem compareTerm_unindexed : (compareTerm (Γ := Γ)).Unindexed := by
  apply PRCode.call_unindexed
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨trivial,trivial⟩
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ⟨trivial,trivial⟩
    | succ i => exact Fin.elim0 i

theorem compareTerm_correct : Bare H ((compares .zero).inst compareTerm) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  apply Chain.holds_all.mpr
  intro y
  apply Chain.holds_iff.mpr
  change C.Holds (Assignment.cons y e) (.eq
    (compareTerm.wk.app (.var .zero)) .zero) ↔
    C.Holds (Assignment.cons y e) (equalAt (.var .zero))
  rw [Chain.holds_eq,Chain.val_app,Chain.val_wk,Chain.val_var,compareTerm,
    Chain.val_lam,PRCode.val_call,Chain.val_zero,equalAt,Chain.holds_eq]
  let f : Term (R::Γ) R := .var .zero
  let d : Assignment C.tower (R::Γ) := Assignment.cons y e
  have w : (fun i => C.val d (PRCode.v2 (f.app .zero) (f.app one) i)) =
      PRCode.v2 (C.val d (f.app .zero)) (C.val d (f.app one)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  erw [w]
  exact C.programs_arithmetic.equal_iff (C.val d (f.app .zero)) (C.val d (f.app one))

/-- A numerical test using the given search variable alone as an oracle.
All other free variables are parameters of the original context. -/
theorem zero_term (hm : searches m ∈ H) {p : Form Γ} (a : Numerical p) :
    ∃ t : Term Γ N, Bare H ((isZero t).iff p) := by
  obtain ⟨t,h⟩ := CoreSearch.compile
    (H := compares .zero :: up H F) (m := .succ m) (u := .zero)
    (List.mem_cons_of_mem _ (searches_up hm F)) (List.mem_cons_self ..)
    (p := p.wk) (a.subst _)
  have s : Bare H ((isZero (t.inst compareTerm)).iff (p.wk.inst compareTerm)) :=
    .mp (.spec compareTerm (.gen (.intro h))) compareTerm_correct
  rw [Form.drop_wk] at s
  exact ⟨_,s⟩

/-- The open matrix of binary comprehension. -/
def matrix (p : Form (N::Γ)) : Form (R::Γ) :=
  .and binaryTest
    (.all N ((Form.eq (.app (.var (.succ .zero)) (.var .zero)) .zero).iff (insertAt R p)))

theorem binary_term (hm : searches m ∈ H) {p : Form (N::Γ)} (a : Numerical p) :
    ∃ t : Term Γ R, Bare H ((matrix p).inst t) := by
  obtain ⟨x,hx⟩ := zero_term (searches_up hm N) a
  let t := opposite (opposite x.lam)
  refine ⟨t, ?_⟩
  have hi : (insertAt R p).subst (Subst.lift (Subst.single t)) = p := by
    rw [insertAt,Form.subst_subst]
    apply Eq.trans _ p.subst_id
    congr 1
    funext _ v
    cases v <;> rfl
  change Bare H (.and (binaryTest.inst t)
    (.all N ((Form.eq (t.wk.app (.var .zero)) .zero).iff
      ((insertAt R p).subst (Subst.lift (Subst.single t))))))
  rw [hi]
  apply Proof.conj
  · apply (allLogic .recursion).complete
    intro (C : Chain .recursion) e _
    rw [Chain.holds_inst,holds_binaryTest]
    intro i
    change apply C (C.val e t) i = C.zero ∨ apply C (C.val e t) i = C.one
    unfold t
    rw [Chain.normalized]
    exact C.binary_indicator _
  · apply Proof.gen
    refine Proof.chain ?_ hx
    apply (allLogic .recursion).complete
    intro (C : Chain .recursion) e _
    let f : Assignment C.tower Γ := fun v => e (.succ v)
    have q : @Eq (Assignment C.tower (N::Γ)) e (Assignment.cons (e .zero) f) := by
      funext _ v
      cases v <;> rfl
    rw [q]
    rw [Chain.holds_iff,Chain.holds_eq,Chain.val_app,Chain.val_wk,Chain.val_var,
      Chain.val_zero,isZero,Chain.holds_eq,Chain.val_zero]
    unfold t
    rw [Chain.normalized,Chain.indicator_zero,Chain.val_lam]
    rfl

/-- A *single* recursion-only term in context Γ. Its specification is the
binary comprehension matrix with this actual term substituted into it. -/
theorem binary_recursion (L : Expansion) (m : Var Γ F) {p : Form (N::Γ)} (hp : Numerical p) :
    ∃ t : Term Γ R, t.Unindexed ∧ Bare [searches m] (((matrix p).expand L).inst t) := by
  obtain ⟨t,d⟩ := binary_term (m := m) (H := [searches m]) (List.mem_cons_self ..) hp
  refine ⟨t.expand L,t.expand_unindexed L,?_⟩
  have z := d.expand L
  rw [Form.expand_inst] at z
  exact z

end Idempotent_Ultrafilters.Higher.Lambda.Minimal
