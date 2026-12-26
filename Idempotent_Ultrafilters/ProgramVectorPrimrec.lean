module

public import Idempotent_Ultrafilters.ProgramVector

/-!
# Extent of the intensional program language on standard numbers

These are statements about the range of the evaluator. In particular,
the converse theorem returns a program, not an equation rule between
programs with the same standard extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open List.Vector
variable {n m : ℕ}

def vector (p : PRCode n) (v : List.Vector ℕ n) := p.eval v.get

private theorem vector_comp (f : PRCode m) (g : Fin m → PRCode n) :
    (f.comp g).vector = fun v => f.vector (ofFn fun i => (g i).vector v) := by
  funext v
  exact congrArg f.eval (funext fun i => (get_ofFn (fun j => (g j).vector v) i).symm)

private theorem vector_prec (f : PRCode n) (g : PRCode (n+2)) :
    (f.prec g).vector = fun v =>
      v.head.rec (f.vector v.tail) fun i y => g.vector (i ::ᵥ y ::ᵥ v.tail) := by
  funext v
  have tail : Fin.tail v.get = v.tail.get := by
    funext j
    exact (get_tail_succ v j).symm
  have body : (fun i y : ℕ => g.eval (Fin.cons i (Fin.cons y (Fin.tail v.get)))) =
      fun i y => g.vector (i ::ᵥ y ::ᵥ v.tail) := by
    funext i y
    apply congrArg g.eval
    funext j
    cases j using Fin.cases with
    | zero => exact (get_cons_zero _ _).symm
    | succ j =>
      rw [Fin.cons_succ,get_cons_succ]
      cases j using Fin.cases with
      | zero => exact (get_cons_zero _ _).symm
      | succ k => rw [Fin.cons_succ,get_cons_succ,tail]
  change Nat.rec (motive := fun _ => ℕ) (f.eval (Fin.tail v.get))
    (fun i y => g.eval (Fin.cons i (Fin.cons y (Fin.tail v.get)))) (v.get 0) = _
  rw [body,tail,get_zero]
  rfl

theorem primitive (p : PRCode n) : Primrec p.vector := by
  induction p with
  | zero => exact Primrec.const 0
  | succ =>
    have h : succ.vector = fun v => v.head.succ := by
      funext v
      exact congrArg Nat.succ (get_zero v)
    rw [h]
    exact Primrec.succ.comp Primrec.vector_head
  | get i => exact Primrec.vector_get.comp .id (.const i)
  | comp f g ih jh =>
    rw [vector_comp]
    exact ih.comp (.vector_ofFn jh)
  | prec f g ih jh =>
    rw [vector_prec]
    exact (Nat.Primrec'.prec (Nat.Primrec'.of_prim ih) (Nat.Primrec'.of_prim jh)).to_prim

theorem represent {f : List.Vector ℕ n → ℕ} (h : Primrec f) :
    ∃ p : PRCode n, p.vector = f := by
  have d := Nat.Primrec'.of_prim h
  clear h
  induction d with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,funext fun v => congrArg Nat.succ (get_zero v)⟩
  | get i => exact ⟨.get i,rfl⟩
  | comp g _ _ ih jh =>
    obtain ⟨p,rfl⟩ := ih
    choose q hq using jh
    exact ⟨p.comp q,(vector_comp _ _).trans (by simp only [hq])⟩
  | prec _ _ ih jh =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := jh
    exact ⟨_,vector_prec p q⟩

end Idempotent_Ultrafilters.Higher.PRCode
