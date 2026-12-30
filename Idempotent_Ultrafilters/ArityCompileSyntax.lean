module

public import Idempotent_Ultrafilters.LambdaLabelResults
public import Idempotent_Ultrafilters.ProgramVectorStandard
public import Idempotent_Ultrafilters.ProgramVectorPrimrec

/-!
# Arithmetic with numerical programs of arbitrary finite arity

A call carries its actual recursion program, not just the function it
computes on the standard numbers. The same program is used inside terms,
also for nested calls and calls containing queries to a real parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

inductive VectorTerm {Γ : Ctx} : Term Γ N → Prop
  | var (v : Var Γ N) : VectorTerm (.var v)
  | zero : VectorTerm .zero
  | succ {t : Term Γ N} : VectorTerm t → VectorTerm (.succ t)
  | prim {f : ℕ → ℕ} (hf : Primrec f) {t : Term Γ N} :
      VectorTerm t → VectorTerm (.app (.prim hf) t)
  | bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) {t u : Term Γ N} :
      VectorTerm t → VectorTerm u → VectorTerm (.app (.app (.bin hf) t) u)
  | read (v : Var Γ R) {t : Term Γ N} : VectorTerm t → VectorTerm (.app (.var v) t)
  | call {n : ℕ} (p : PRCode n) {x : Fin n → Term Γ N} :
      (∀ i, VectorTerm (x i)) → VectorTerm (p.call x)

inductive VectorArithmetic : {Γ : Ctx} → Form Γ → Prop
  | eq {Γ : Ctx} {x y : Term Γ N} : VectorTerm x → VectorTerm y → VectorArithmetic (.eq x y)
  | bot {Γ : Ctx} : VectorArithmetic (.bot (Γ := Γ))
  | imp {Γ : Ctx} {p q : Form Γ} :
      VectorArithmetic p → VectorArithmetic q → VectorArithmetic (.imp p q)
  | and {Γ : Ctx} {p q : Form Γ} :
      VectorArithmetic p → VectorArithmetic q → VectorArithmetic (.and p q)
  | all {Γ : Ctx} {p : Form (N :: Γ)} : VectorArithmetic p → VectorArithmetic (.all N p)
  | ex {Γ : Ctx} {p : Form (N :: Γ)} : VectorArithmetic p → VectorArithmetic (.ex N p)

variable {Γ : Ctx}

theorem ArTerm.vector {t : Term Γ N} (h : ArTerm t) : VectorTerm t := by
  induction h with
  | var v => exact .var v
  | zero => exact .zero
  | succ _ i => exact .succ i
  | prim h _ i => exact .prim h i
  | bin h _ _ i j => exact .bin h i j
  | read v _ i => exact .read v i

theorem Arithmetic.vector {p : Form Γ} (h : Arithmetic p) : VectorArithmetic p := by
  induction h with
  | eq x y => exact .eq x.vector y.vector
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j
  | and _ _ i j => exact .and i j
  | all _ i => exact .all i
  | ex _ i => exact .ex i

theorem VectorArithmetic.localForm {p : Form Γ} (h : VectorArithmetic p) : Low.LocalForm p := by
  induction h with
  | eq | bot => trivial
  | imp _ _ i j | and _ _ i j => exact ⟨i,j⟩
  | all _ i | ex _ i => exact ⟨Or.inl rfl,i⟩

theorem VectorTerm.primrec {t : Term Γ N} (ht : VectorTerm t)
    {α : Type} [Primcodable α] (γ : α → ctx Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => v.interp (γ a)))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => v.interp (γ a) i)) :
    Primrec (β := ℕ) fun a => t.interp (γ a) := by
  induction ht with
  | var v => exact hn v
  | zero => exact Primrec.const 0
  | succ _ ih => exact Primrec.succ.comp ih
  | prim h _ ih => exact h.comp ih
  | bin h _ _ ih jh => exact h.comp ih jh
  | read v _ ih => exact (hr v).comp Primrec.id ih
  | @call n p x _ ih =>
    let f (a : α) (i : Fin n) := (show ℕ from (x i).interp (γ a))
    have k : Primrec (fun a => List.Vector.ofFn (f a)) := .vector_ofFn ih
    have d : (fun a => (show ℕ from (p.call x).interp (γ a))) =
        fun a => p.vector (List.Vector.ofFn (f a)) := by
      funext a
      refine (p.call_interp x (γ a)).trans (congrArg p.eval ?_)
      funext i
      exact (List.Vector.get_ofFn (f a) i).symm
    rw [d]
    exact p.primitive.comp k

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
