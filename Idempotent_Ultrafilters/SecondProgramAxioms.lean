module

public import Idempotent_Ultrafilters.SecondProgramNames

/-! # Closed equations for numerical programs in two sorts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Programs

open PRCode (Vocabulary)
open Fc.Programs (Rule lhs rhs Valid)
variable {V : Vocabulary} {n : ℕ} {S : System}

def close : ℕ → Form → Form
  | 0,p => p
  | k+1,p => close k p.all

theorem holds_close (S : System) (v : List S.Num) (w : List (Set S.Num)) (n : ℕ) (p : Form) :
    (close n p).holds S v w ↔ ∀ x : Fin n → S.Num, p.holds S (List.ofFn x ++ v) w := by
  induction n generalizing p with
  | zero => simp [close]
  | succ k ih =>
    rw [close,ih]
    simp only [Form.holds_all]
    constructor
    · intro h x
      rw [List.ofFn_succ,List.cons_append]
      exact h _ _
    · intro h x a
      simpa only [List.ofFn_succ,List.cons_append,Fin.cons_zero,Fin.cons_succ]
        using h (Fin.cons a x)

noncomputable section

def equationWith (R V : Vocabulary) (r : Rule n) :=
  let x := fun i : Fin n => Term.var i.val
  close n (.eq (lhs (terms R) r x) (rhs V (terms R) r x))

def equation (V : Vocabulary) (r : Rule n) := equationWith V V r

def Scheme (V : Vocabulary) (q : Form) : Prop := ∃ n, ∃ r : Rule n, q = equation V r

theorem equationWith_iff (R V : Vocabulary) (S : System) (r : Rule n) :
    (equationWith R V r).holds S [] [] ↔
      ∀ x, lhs (ops R S) r x = rhs V (ops R S) r x := by
  rw [equationWith,holds_close]
  apply forall_congr'
  intro x
  have e : (fun i : Fin n => (Term.var i.val).eval S (List.ofFn x ++ [])) = x := by
    funext i
    simp [Term.eval]
  rw [Form.holds,(eval_maps R S _).lhs,(eval_maps R S _).rhs,e]

theorem equation_iff (V : Vocabulary) (S : System) (r : Rule n) :
    (equation V r).holds S [] [] ↔
      ∀ x, lhs (ops V S) r x = rhs V (ops V S) r x :=
  equationWith_iff V V S r

theorem equationWith_sound (R V : Vocabulary) (r : Rule n) (D : Set (Set ℕ)) :
    (equationWith R V r).holds (System.onNaturals D) [] [] := by
  rw [equationWith_iff]
  intro x
  exact ((nat_maps R D).lhs r x).trans
    ((Fc.Programs.standard_rule V r x).trans ((nat_maps R D).rhs V r x).symm)

theorem Scheme.sound {q : Form} (hq : Scheme V q) (D : Set (Set ℕ)) :
    q.holds (System.onNaturals D) [] [] := by
  obtain ⟨n,r,rfl⟩ := hq
  exact equationWith_sound V V r D

theorem valid_of_holds (a : ∀ q, Scheme V q → q.holds S [] []) : Valid V (ops V S) :=
  fun r => (equation_iff V S r).mp (a _ ⟨_,r,rfl⟩)

theorem implements (d : Valid V (ops V S)) : V.Implements S.carrier d.model where
  zero := rfl
  succ := rfl
  unary p := funext fun i => d (.unary p) (PRCode.v1 i)
  binary p := funext fun i => funext fun j => d (.binary p) (PRCode.v2 i j)

end
end Idempotent_Ultrafilters.Higher.Second.Programs
