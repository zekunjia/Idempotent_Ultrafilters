module

public import Idempotent_Ultrafilters.ArithmeticScopeOperation
public import Idempotent_Ultrafilters.LambdaFirstOrder
public import Idempotent_Ultrafilters.LambdaElementaryFrame
public import Idempotent_Ultrafilters.LambdaInvariance

/-! # Interpreting arbitrary arithmetic formulas as operations on a binary row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row

open Chain Frame.Scope

variable {C : Chain .recursion} {Γ : Ctx} {v : C.Framed false}

abbrev Input (C : Chain .recursion) (Γ : Ctx) :=
  C.Num → Elem C R → Assignment C.tower Γ

structure Packed (v : C.Framed false) (e : Input C Γ) : Prop where
  num : ∀ i : Var Γ N, ComputesTerm v.model (fun z X => embed C (e z X i))
  real : ∀ i : Var Γ R, (∀ z X, embed C (e z X i) = X) ∨
    ∃ B : Elem C R, ∀ z X, embed C (e z X i) = B

variable {e : Input C Γ}

noncomputable def next (v : C.Framed false) (e : Input C Γ) : Input C (N::Γ) :=
  fun z X => Assignment.cons (repr C (v.model.right z)) (e (v.model.left z) X)

theorem Packed.next (a : Packed v e) : Packed v (next v e) := by
  constructor
  · intro i
    cases i with
    | zero =>
      exact (ComputesTerm.base (C := v.model) (v := v.model.right)
        Frame.Poly.last.right).congr fun _ _ => (embed_repr C _).symm
    | succ i => exact (a.num i).reindex (i := v.model.left) Frame.Poly.last.left
  · intro i
    cases i with
    | succ i =>
      rcases a.real i with d|⟨B,d⟩
      · exact .inl fun _ _ => d _ _
      · exact .inr ⟨B,fun _ _ => d _ _⟩

theorem Packed.term (a : Packed v e) {t : Term Γ N} (d : ArTerm t) :
    ComputesTerm v.model fun z X => C.val (e z X) t := by
  induction d with
  | var i => exact a.num i
  | zero => exact ComputesTerm.base (v := fun _ => v.model.zero) (Frame.Poly.const _)
  | succ _ ih =>
    exact (ih.map (v := v.model.succ) Frame.Poly.last.succ).congr
      fun _ _ => (Chain.val_succ _).symm
  | prim h _ ih =>
    exact ih.map (v := v.model.unary h) (Frame.Poly.last.unary h)
  | bin h _ _ ih jh => exact ih.binary jh h
  | read i _ ih =>
    rcases a.real i with w|⟨B,w⟩
    · exact ih.read.congr fun z X =>
        congrArg (fun u => apply C u _) (w z X).symm
    · exact (ih.map (v := apply C B) (Frame.Poly.read (C := v.model) B Frame.Poly.last)).congr
        fun z X => congrArg (fun u => apply C u _) (w z X).symm

theorem Packed.formula (a : Packed v e) {p : Form Γ} (d : Arithmetic p) :
    ComputesRow v.model fun z X => C.Holds (e z X) p := by
  induction d with
  | eq t u => exact ((a.term t).equal (a.term u)).congr fun _ _ => holds_eq.symm
  | bot =>
    have f := ComputesRow.fixed (C := v.model) (f := fun _ => v.model.zero)
      (g := fun _ => v.model.zero) (.const _) (.const _)
    exact f.neg.congr fun _ _ => iff_of_false (fun d => d rfl) holds_bot
  | imp _ _ ih jh =>
    exact ((ih a).imp (jh a)).congr fun _ _ => holds_imp.symm
  | and _ _ ih jh =>
    exact ((ih a).both (jh a)).congr fun _ _ => holds_and.symm
  | @all Γ p _ ih =>
    apply (ComputesRow.all (C := v.model) (P := fun z X i =>
      C.Holds (Assignment.cons (repr C i) (e z X)) p) (ih (e := Row.next v e) a.next)).congr
    exact fun _ _ => all_num.symm
  | @ex Γ p _ ih =>
    apply (ComputesRow.ex (C := v.model) (P := fun z X i =>
      C.Holds (Assignment.cons (repr C i) (e z X)) p) (ih (e := Row.next v e) a.next)).congr
    exact fun _ _ => exists_num.symm

noncomputable def inputs (B : Thread C.tower R) (e : Assignment C.tower []) :
    Input C [N,R,R] :=
  fun z X => Assignment.cons (repr C z)
    (Assignment.cons (repr C X) (Assignment.cons B e))

theorem packed (v : C.Framed false) (B : Thread C.tower R) (e : Assignment C.tower []) :
    Packed v (inputs B e) := by
  constructor
  · intro i
    cases i with
    | zero =>
      exact (ComputesTerm.base (C := v.model) (v := fun x => x)
        Frame.Poly.last).congr fun _ _ => (embed_repr C _).symm
    | succ i => cases i with
      | succ i => cases i with
        | succ i => nomatch i
  · intro i
    cases i with
    | succ i => cases i with
      | zero => exact .inl fun _ _ => embed_repr C _
      | succ i => cases i with
        | zero => exact .inr ⟨embed C B,fun _ _ => rfl⟩
        | succ i => nomatch i

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row
