module

public import Idempotent_Ultrafilters.FcCount
public import Idempotent_Ultrafilters.ProgramVocabulary

/-! # An intensional library of primitive recursive symbols

Two dummy leading arguments and one trailing argument separate the
library from every unary and binary symbol. The first dummy argument
also distinguishes program names: off the zero slice, the value of a
symbol is an injective syntactic tag. No equations about that slice
are used by the elementary proof rules.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

namespace PRCode

private inductive Tree
  | atom (i : ℕ)
  | fork (a b : Tree)
  deriving Countable

private def pack : {n : ℕ} → (Fin n → Tree) → Tree
  | 0, _ => .atom 0
  | _+1, f => .fork (f 0) (pack (Fin.tail f))

private theorem pack_injective {n : ℕ} : Function.Injective (pack (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => nomatch i
  | succ k ih =>
    intro f g e
    rw [pack,pack,Tree.fork.injEq] at e
    exact (Fin.cons_self_tail f).symm.trans
      ((congrArg₂ Fin.cons e.1 (ih e.2)).trans (Fin.cons_self_tail g))

private def syntaxTree : {n : ℕ} → PRCode n → Tree
  | _, .zero => .atom 0
  | _, .succ => .atom 1
  | _, .get i => .atom (i.val+2)
  | _, .comp (m := m) f g => .fork (.atom m) (.fork (syntaxTree f) (pack fun i => syntaxTree (g i)))
  | _, .prec f g => .fork (.fork (.atom 0) (syntaxTree f)) (syntaxTree g)

private theorem syntax_injective {n : ℕ} : Function.Injective (syntaxTree (n := n)) := by
  intro p q e
  induction p with
  | zero => cases q <;> simp [syntaxTree] at e ⊢
  | succ => cases q <;> simp [syntaxTree] at e ⊢
  | get i =>
    cases q <;> simp [syntaxTree] at e ⊢
    exact Fin.ext e
  | @comp n m f g ih jh =>
    cases q <;> simp [syntaxTree] at e
    obtain ⟨rfl,r,s⟩ := e
    exact congrArg₂ comp (ih r) (funext fun i => jh i (congrFun (pack_injective s) i))
  | prec f g ih jh =>
    cases q <;> simp [syntaxTree] at e
    exact congrArg₂ prec (ih e.1) (jh e.2)

instance (n : ℕ) : Countable (PRCode n) := syntax_injective.countable

end PRCode

namespace Fc.Programs

open Ty

variable {Γ : Ctx} {n : ℕ}
noncomputable section

def tag (p : PRCode n) : ℕ := (Countable.exists_injective_nat (PRCode n)).choose p
theorem tag_injective (n : ℕ) : Function.Injective (tag (n := n)) :=
  (Countable.exists_injective_nat (PRCode n)).choose_spec

def tuple : (n : ℕ) → (Fin n → ℕ) → Args n
  | 0,_ => (0 : ℕ)
  | k+1,x => (x 0,tuple k (Fin.tail x))

def take : (n : ℕ) → Args n → Fin n → ℕ
  | 0,_ => Fin.elim0
  | k+1,a => Fin.cons a.1 (take k a.2)

theorem take_tuple (x : Fin n → ℕ) : take n (tuple n x) = x := by
  induction n with
  | zero => exact funext fun i => nomatch i
  | succ k ih =>
    change Fin.cons (x 0) (take k (tuple k (Fin.tail x))) = x
    rw [ih]
    exact Fin.cons_self_tail x

theorem take_pr (n : ℕ) (i : Fin n) : Primrec (fun x => take n x i) := by
  induction n with
  | zero => exact nomatch i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [take,Fin.cons_zero]
      exact Primrec.fst
    | succ j =>
      simp only [take,Fin.cons_succ]
      exact (ih j).comp Primrec.snd

def symbol (p : PRCode n) (z : Args (n+2)) : ℕ :=
  if z.1 = 0 then PRCode.standard.run p (take n z.2.2) else tag p

theorem primitive (p : PRCode n) : Primrec (symbol p) := by
  have e : Primrec (fun x => PRCode.standard.run p (take n x)) := by
    refine (p.primitive.comp (Primrec.vector_ofFn (take_pr n))).of_eq ?_
    intro x
    exact congrArg p.eval (funext (List.Vector.get_ofFn _))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (e.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const _)

theorem distinct (n : ℕ) : Function.Injective (symbol (n := n)) := by
  intro p q e
  apply tag_injective n
  simpa only [symbol,Nat.one_ne_zero,ite_false] using
    congrFun e (1,0,tuple n (fun _ => 0))

def name (p : PRCode n) : Term Γ (low (n+1)) :=
  .app 0 (low (n+1)) (.app 0 (low (n+2)) (.prim (n+2) (symbol p) (primitive p)) (.num 0)) (.num 0)

def feed : {n : ℕ} → Term Γ (low (n+1)) → (Fin n → Term Γ N) → Term Γ N
  | 0,f,_ => .app 0 N f (.num 0)
  | k+1,f,x => feed (.app 0 (low (k+1)) f (x 0)) (Fin.tail x)

def run (p : PRCode n) (x : Fin n → Term Γ N) : Term Γ N := feed (name p) x

theorem eval_feed (e : Env Γ) (f : Term Γ (low (n+1))) (x : Fin n → Term Γ N) :
    (feed f x).eval e = (show Low (n+1) from f.eval e).val (tuple n fun i => (x i).eval e) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [feed,ih]
    rfl

theorem eval_run (e : Env Γ) (p : PRCode n) (x : Fin n → Term Γ N) :
    (run p x).eval e = PRCode.standard.run p (fun i => (x i).eval e) := by
  rw [run,eval_feed]
  change symbol p (0,0,tuple n fun i => (x i).eval e) = _
  exact congrArg (PRCode.standard.run p) (take_tuple (fun i => (x i).eval e))

end
end Fc.Programs
end Idempotent_Ultrafilters.Higher
