module

public import Idempotent_Ultrafilters.FcValues
public import Idempotent_Ultrafilters.NumericalFrame

/-!
# Numerical transfer for combinator chains

Unary and binary arithmetic expressions compile to arity-indexed expressions.
Representatives for infinitely many numerical parameters need only cohere
eventually on each particular expression.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

open Filter Ty

def compile : Lambda.Pure → Pure 0
  | .var i => .var i
  | .zero => .num 0
  | .succ p => .app 0 (.prim 0 Nat.succ Primrec.succ) (compile p)
  | @Lambda.Pure.prim f h p => .app 0 (.prim 0 f h) (compile p)
  | @Lambda.Pure.bin f h p q =>
    .app 0 (.app 1 (.prim 1 (Function.uncurry f) h) (compile p)) (compile q)

theorem compile_val (p : Lambda.Pure) (x : ℕ → ℕ) :
    (compile p).val x = p.val x := by
  induction p with
  | var | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
  | @prim f _ _ ih => exact congrArg f ih
  | @bin f _ _ _ ih jh => exact congr (congrArg f ih) jh

variable {rules : ArithmeticRules} (C : Chain rules)

def carrier : Lambda.Henkin.Carrier where
  Num := C.Num
  Real := Elem C R
  Functional := Elem C F
  read := apply C 0 N
  answer := apply C 1 N
  zero := C.zero
  succ := C.succ
  unary := C.unary
  binary := C.binary

abbrev «calc» (x : ℕ → C.Num) : Lambda.Pure → C.Num := C.carrier.calc x

private def filled (y : ℕ → Thread C.tower N) {k : ℕ} (p : Pure k) : Thread C.tower (low k) where
  val n := p.fill (fun i => (y i).val n)
  stable := by
    induction p with
    | var i => exact (y i).stable
    | num | prim => exact Eventually.of_forall fun _ => rfl
    | app k _ _ ih jh =>
      filter_upwards [ih,jh] with n e d
      exact congrArg₂ (Term.app 0 (low k)) e d

private theorem calc_embed (y : ℕ → Thread C.tower N) (p : Lambda.Pure) :
    C.calc (fun i => embed C (y i)) p = embed C (C.filled y (compile p)) := by
  induction p with
  | var | zero => rfl
  | succ _ ih => exact congrArg C.succ ih
  | prim h _ ih => exact congrArg (C.unary h) ih
  | bin h _ _ ih jh => exact congrArg₂ (C.binary h) ih jh

theorem arith (C : Chain .indexed) (p q : Lambda.Pure) (h : ∀ x, p.val x = q.val x) (x : ℕ → C.Num) :
    C.calc x p = C.calc x q := by
  choose y hy using fun i => embed_surjective C N (x i)
  rw [← funext hy,calc_embed,calc_embed]
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun n => Proof.defining (.arithmetic
    (compile p) (compile q) (Pure.derive fun u => by rw [compile_val,compile_val,h])
    (fun i => (y i).val n))

theorem succ_ne_zero (x : C.Num) : C.succ x ≠ C.zero := by
  obtain ⟨t,rfl⟩ := embed_surjective C N x
  intro e
  change embed C (Thread.app 0 N (Assignment.eval C.emptyAssignment (un Nat.succ Primrec.succ)) t) =
    embed C (Assignment.eval C.emptyAssignment (.num 0)) at e
  obtain ⟨n,b⟩ := ((embed_eq C).mp e).exists
  exact (C.stage n).safe (.mp (.nonzero (t.val n)) b)

theorem succ_injective : Function.Injective C.succ := by
  intro a b e
  obtain ⟨x,rfl⟩ := embed_surjective C N a
  obtain ⟨y,rfl⟩ := embed_surjective C N b
  apply (embed_eq C).mpr
  change embed C (Thread.app 0 N (Assignment.eval C.emptyAssignment (un Nat.succ Primrec.succ)) x) =
    embed C (Thread.app 0 N (Assignment.eval C.emptyAssignment (un Nat.succ Primrec.succ)) y) at e
  exact ((embed_eq C).mp e).mono fun n h => .mp (.injective (x.val n) (y.val n)) h

theorem numeral_succ (n : ℕ) : C.numeral (n+1) = C.succ (C.numeral n) := by
  symm
  change embed C (Thread.app 0 N (Assignment.eval C.emptyAssignment (un Nat.succ Primrec.succ))
    (Assignment.eval C.emptyAssignment (.num n))) =
    embed C (Assignment.eval C.emptyAssignment (.num (n+1)))
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun _ => Proof.defining (.numeral n)

theorem calc_num (x : ℕ → C.Num) (n : ℕ) : C.calc x (Lambda.Pure.num n) = C.numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg C.succ ih).trans (C.numeral_succ n).symm

theorem numeral_calc (n : ℕ) : C.numeral n = C.calc (fun _ => C.zero) (Lambda.Pure.num n) :=
  (C.calc_num _ n).symm

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
