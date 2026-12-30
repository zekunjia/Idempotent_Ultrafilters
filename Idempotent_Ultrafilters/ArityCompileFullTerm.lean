module

public import Idempotent_Ultrafilters.ArityCompileResults
public import Idempotent_Ultrafilters.ArithmeticFullCompile

/-!
# Full-space evaluation and the exact number of oracle occurrences

For the external semantics only, an arbitrary program can be evaluated
by its standard primitive recursive function after packing the arguments.
This changes neither the number nor the multiplicity of oracle reads.
The internal compiler uses the program-preserving factorization instead.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity

open Modulus PRCode

variable {Γ : Ctx} {σ : Ty} {n : ℕ}

private theorem distinct (a : Var Γ N) (b : Var Γ R) : slot a ≠ slot b := by
  induction Γ with
  | nil => cases a
  | cons σ Γ ih =>
    cases a with
    | zero => cases b with | succ b => exact Nat.zero_ne_add_one _
    | succ a =>
      cases b with
      | zero => exact Nat.succ_ne_zero _
      | succ b => exact Nat.succ_ne_succ_iff.mpr (ih a b)

private theorem no_reads {t : Term Γ σ} (h : RecOnly t) (v : Var Γ R) :
    uses t (slot v) = 0 := by
  induction h with
  | zero => rfl
  | var a => exact ite_eq_right (distinct a v)
  | succ _ i => exact i v
  | curry _ i => exact i v.succ
  | recursion _ _ _ i j k =>
    have b := j (.succ (.succ v))
    simp only [slot] at b
    simp only [uses,b,i v,k v,Nat.zero_add]

private theorem supply_reads (k : ℕ) (t : Term Γ (RecOnly.arity k)) (x : Fin k → Term Γ N)
    (i : ℕ) : uses (supply k t x) i = uses (tuple x) i + uses t i := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    rw [supply,ih,tuple]
    simp only [uses,Nat.add_zero,Nat.add_assoc]
    rfl

theorem call_reads (p : PRCode n) (x : Fin n → Term Γ N) (v : Var Γ R) :
    uses (p.call x) (slot v) = uses (tuple x) (slot v) := by
  have h : RecOnly (Term.inject Γ p.compile) :=
    p.compile_recOnly.rename (fun v => nomatch v)
  rw [call,supply_reads,no_reads h,Nat.add_zero]

private theorem supply_eval (k : ℕ) (t : Term Γ (RecOnly.arity k)) (x : Fin k → Term Γ N)
    (γ : Env Γ) (a : (RecOnly.arity k).den) (h : Related _ (eval t γ) a) :
    eval (supply k t x) γ = RecOnly.feed k a (List.Vector.ofFn fun i => eval (x i) γ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [supply,RecOnly.feed]
    erw [List.Vector.head_ofFn,List.Vector.tail_ofFn]
    exact ih (t.app (x 0)) (Fin.tail x) _ (h _ _ rfl)

theorem call_eval (p : PRCode n) (x : Fin n → Term Γ N) (γ : Env Γ) :
    eval (p.call x) γ = p.eval (fun i => eval (x i) γ) :=
  (supply_eval _ _ x γ _ (closed p.compile γ)).trans (p.compile_interp _)

private theorem unary_pr (p : PRCode 1) : Primrec (standard.unary p) := by
  have a : Primrec (fun i : ℕ => List.Vector.ofFn (v1 i)) := by
    apply Primrec.vector_ofFn
    intro i
    fin_cases i
    exact Primrec.id
  have b : standard.unary p = fun i => p.vector (List.Vector.ofFn (v1 i)) := by
    funext i
    exact congrArg p.eval (funext fun j => (List.Vector.get_ofFn (v1 i) j).symm)
  rw [b]
  exact p.primitive.comp a

private theorem tuple_eval (x : Fin n → Term Γ N) (γ : Env Γ) :
    eval (tuple x) γ = pack standard (fun i => eval (x i) γ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [tuple,pack,std_pair]
    exact congrArg (Nat.pair (eval (x 0) γ)) (ih (Fin.tail x))

private theorem tuple_reads (x y : Fin n → Term Γ N) (j : ℕ)
    (h : ∀ i, uses (x i) j = uses (y i) j) : uses (tuple x) j = uses (tuple y) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tuple,uses,h,ih (Fin.tail x) (Fin.tail y) (fun i => h i.succ)]

theorem ordinary {t : Term Γ N} (h : VectorTerm t) :
    ∃ b : Term Γ N, ArTerm b ∧ (∀ γ : Env Γ, eval b γ = eval t γ) ∧
      ∀ v : Var Γ R, uses b (slot v) = uses t (slot v) := by
  induction h with
  | var v => exact ⟨_,.var v,fun _ => rfl,fun _ => rfl⟩
  | zero => exact ⟨_,.zero,fun _ => rfl,fun _ => rfl⟩
  | succ _ i =>
    obtain ⟨b,r,a,d⟩ := i
    exact ⟨_,.succ r,fun γ => congrArg Nat.succ (a γ),d⟩
  | @prim f g _ _ i =>
    obtain ⟨b,r,a,d⟩ := i
    exact ⟨_,.prim g r,fun γ => congrArg f (a γ),fun v => congrArg (· + 0) (d v)⟩
  | @bin f g _ _ _ _ i j =>
    obtain ⟨b,r,a,d⟩ := i
    obtain ⟨c,s,z,e⟩ := j
    exact ⟨_,.bin g r s,fun γ => congrArg₂ f (a γ) (z γ),fun v => by simp only [uses,d,e]⟩
  | read v _ i =>
    obtain ⟨b,r,a,d⟩ := i
    exact ⟨_,.read v r,fun γ => congrArg (γ v : ℕ → ℕ) (a γ),fun w => by simp only [uses,d]⟩
  | @call n p x _ ih =>
    choose y r a d using ih
    refine ⟨_,.prim (unary_pr (unary p)) (ar_tuple r),?_,?_⟩
    · intro γ
      change standard.unary (unary p) (eval (tuple y) γ) = _
      erw [tuple_eval,unary_pack standard_arithmetic,call_eval]
      exact congrArg p.eval (funext fun i => a i γ)
    · intro v
      rw [uses,uses,Nat.add_zero,call_reads]
      exact tuple_reads y x _ (fun i => d i v)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity
