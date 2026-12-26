module

public import Idempotent_Ultrafilters.LambdaFrame
public import Idempotent_Ultrafilters.LambdaOpenGraph
public import Idempotent_Ultrafilters.LambdaInvariance
public import Idempotent_Ultrafilters.LambdaFirstOrder

/-! # Reading nested numerical terms with a distinguished real input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool} {w : C.Framed idx}

abbrev Input (C : Chain rules) (Γ : Ctx) := C.Num → Elem C R → Assignment C.tower Γ

structure ReadsIn (w : C.Framed idx) (e : Input C Γ) : Prop where
  num : ∀ v : Var Γ N, w.model.Readable fun i X => embed C (e i X v)
  real : ∀ v : Var Γ R, (∀ i X, embed C (e i X v) = X) ∨
    ∃ B, ∀ i X, embed C (e i X v) = B

namespace ReadsIn

variable {e : Input C Γ}

noncomputable def bind (w : C.Framed idx) (e : Input C Γ) : Input C (N::Γ) :=
  fun i X => Assignment.cons (repr C (w.model.right i)) (e (w.model.left i) X)

theorem next (d : ReadsIn w e) : ReadsIn w (bind w e) := by
  constructor
  · intro v
    cases v with
    | zero =>
      exact (Frame.Readable.fixed (x := w.model.right) Frame.Poly.last.right).congr
        fun i _ => (embed_repr C (w.model.right i)).symm
    | succ v => exact (d.num v).pull (i := w.model.left) Frame.Poly.last.left
  · intro v
    cases v with
    | succ v =>
      rcases d.real v with l|⟨B,b⟩
      · exact Or.inl (fun i X => l (w.model.left i) X)
      exact Or.inr ⟨B,fun i X => b (w.model.left i) X⟩

theorem input (a : Assignment C.tower Γ) :
    ReadsIn w (Γ := R::Γ) (fun _ X => Assignment.cons (repr C X) a) := by
  constructor
  · intro v
    cases v with
    | succ v =>
      exact Frame.Readable.fixed (C := w.model) (x := fun _ => embed C (a v)) (.const _)
  · intro v
    cases v with
    | zero => exact Or.inl (fun _ X => embed_repr C X)
    | succ v => exact Or.inr ⟨embed C (a v),fun _ _ => rfl⟩

theorem term (d : ReadsIn w e) (hu : w.model.Projects) {t : Term Γ N} (a : ArTerm t) :
    w.model.Readable fun i X => C.val (e i X) t := by
  induction a with
  | var v => exact d.num v
  | zero => exact Frame.Readable.fixed (C := w.model) (x := fun _ => C.zero) (.const _)
  | succ _ ih =>
    exact (ih.unary hu C.succ Frame.Poly.last.succ).congr fun _ _ => (Chain.val_succ _).symm
  | prim h _ ih => exact ih.unary hu (C.unary h) (Frame.Poly.last.unary h)
  | bin h _ _ ih jh => exact ih.binary jh hu h
  | @read v t _ ih =>
    rcases d.real v with h|⟨B,h⟩
    · apply (ih.lookup hu).congr
      intro i X
      exact congrArg (fun f => apply C f (C.val (e i X) t)) (h i X).symm
    apply (ih.unary hu (w.model.read B)
      (Frame.Poly.read (C := w.model) B Frame.Poly.last)).congr
    intro i X
    exact congrArg (fun f => apply C f (C.val (e i X) t)) (h i X).symm

end ReadsIn

abbrev Varies (C : Chain) (e : Input C Γ) := ReadsIn C.indexedFrame e

theorem Varies.input {C : Chain} (a : Assignment C.tower Γ) :
    Varies C (Γ := R::Γ) (fun _ X => Assignment.cons (repr C X) a) :=
  ReadsIn.input a

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
