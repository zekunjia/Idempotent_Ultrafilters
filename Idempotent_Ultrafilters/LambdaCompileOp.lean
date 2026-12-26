module

public import Idempotent_Ultrafilters.LambdaOp
public import Idempotent_Ultrafilters.LambdaTemplate

/-!
# Compiling operations into a single arithmetic template

One numerical predicate stores the tests and the graphs of the reindexing
functions at distinct addresses. Its zeroth column is reserved for the
initial predicate. The free input predicate is always read in column zero.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

open Internal.Truth (Expr)

variable {C : Frame indexed}

private def fork (A B : C.Num → Prop) (w : C.Num) : Prop :=
  (C.left w = C.zero ∧ A (C.right w)) ∨ (C.left w ≠ C.zero ∧ B (C.right w))

private theorem fork_numeric {A B : C.Num → Prop}
    (a : Numeric C [N] (fun e => A e.2)) (b : Numeric C [N] (fun e => B e.2)) :
    Numeric C [N] (fun e => fork (C := C) A B e.2) := by
  have i : Poly C [N] (fun e => (e.2 : C.Num)) := Poly.last
  have d := Numeric.zero i.left
  exact (d.and (a.sub_one (P := A) i.right)).or (d.neg.and (b.sub_one (P := B) i.right))

private theorem fork_zero (A B : C.Num → Prop) (z : C.Num) :
    fork (C := C) A B (C.pair C.zero z) ↔ A z := by simp [fork]

private theorem fork_one (A B : C.Num → Prop) (z : C.Num) :
    fork (C := C) A B (C.pair (C.numeral 1) z) ↔ B z := by
  have h : C.numeral 1 ≠ C.zero := C.succ_ne_zero C.zero
  simp [fork,h]

private def graph (f : C.Num → C.Num) (w : C.Num) := f (C.left w) = C.right w

private theorem graph_numeric {f : C.Num → C.Num}
    (h : Poly C [N] (fun e => f e.2)) :
    Numeric C [N] (fun e => graph (C := C) f e.2) := by
  have i : Poly C [N] (fun e => (e.2 : C.Num)) := Poly.last
  apply Numeric.eq (b := i.right)
  apply h.pre (Δ := [N]) (fun e => ((), C.left e.2))
  intro σ v
  cases v with
  | zero => exact i.left
  | succ v => nomatch v

private def Addresses (A B : C.Num → Prop)
    (d : Internal.Truth.Term → Internal.Truth.Term) : Prop :=
  ∀ t z, B (C.value (d t) z) ↔ A (C.value t z)

private theorem Addresses.zero {A B R : C.Num → Prop}
    {d : Internal.Truth.Term → Internal.Truth.Term}
    (h : Addresses (C := C) (fork (C := C) A B) R d) :
    Addresses (C := C) A R (fun t => d (.pair (.num 0) t)) := by
  intro t z
  exact (h _ z).trans (by rw [C.value_pair, C.value_num, C.numeral_zero, fork_zero])

private theorem Addresses.one {A B R : C.Num → Prop}
    {d : Internal.Truth.Term → Internal.Truth.Term}
    (h : Addresses (C := C) (fork (C := C) A B) R d) :
    Addresses (C := C) B R (fun t => d (.pair (.num 1) t)) := by
  intro t z
  exact (h _ z).trans (by rw [C.value_pair, C.value_num, fork_one])

/-- Allow the local oracle to sit anywhere in a larger table, with a
translation of its query terms into addresses of the larger table. -/
private theorem compile_aux (p : Op C) :
    ∃ A : C.Num → Prop, (Numeric C [N] fun e => A e.2) ∧
      ∀ d : Internal.Truth.Term → Internal.Truth.Term, ∃ q : Expr,
      ∀ R, Addresses (C := C) A R d → ∀ (Y : C.Num → Prop) z,
        C.run R Y q z ↔ p.eval (fun w => Y (C.pair C.zero w)) z := by
  induction p with
  | test P h =>
    refine ⟨P,h,fun d => ⟨.probe (d .arg),fun _ h _ z => ?_⟩⟩
    simpa only [Frame.run,eval,C.value_arg] using h .arg z
  | read =>
    refine ⟨fun w => w = C.zero, Numeric.zero Poly.last,
      fun _ => ⟨.prev (.pair (.num 0) .arg),fun _ _ _ z => ?_⟩⟩
    simp [Frame.run,eval]
  | neg _ ih =>
    obtain ⟨A,a,ih⟩ := ih
    refine ⟨A,a,fun d => ?_⟩
    obtain ⟨q,g⟩ := ih d
    exact ⟨.neg q,fun _ h Y z => not_congr (g _ h Y z)⟩
  | conj _ _ ih jh =>
    obtain ⟨A,a,ih⟩ := ih
    obtain ⟨B,b,jh⟩ := jh
    refine ⟨_,fork_numeric a b,fun d => ?_⟩
    obtain ⟨p,g⟩ := ih (fun t => d (.pair (.num 0) t))
    obtain ⟨q,k⟩ := jh (fun t => d (.pair (.num 1) t))
    exact ⟨.conj p q,fun _ h Y z => and_congr (g _ h.zero Y z) (k _ h.one Y z)⟩
  | ex _ ih =>
    obtain ⟨A,a,ih⟩ := ih
    refine ⟨A,a,fun d => ?_⟩
    obtain ⟨q,g⟩ := ih d
    exact ⟨.ex q,fun _ h Y z => exists_congr fun m => g _ h Y (C.pair z m)⟩
  | pre f h _ ih =>
    obtain ⟨A,a,ih⟩ := ih
    refine ⟨_,fork_numeric (graph_numeric h) a,fun d => ?_⟩
    obtain ⟨q,g⟩ := ih (fun t => d (.pair (.num 1) t))
    refine ⟨.ex (.conj (.probe (d (.pair (.num 0) .arg))) (.atArg (.right .arg) q)),
      fun R r Y z => ?_⟩
    have gr (m : C.Num) : R (C.value (d (.pair (.num 0) .arg)) (C.pair z m)) ↔ f z = m := by
      simpa only [C.value_arg,graph,C.left_pair,C.right_pair] using r.zero .arg (C.pair z m)
    simp only [Frame.run, gr, C.value_right, C.value_arg, C.right_pair, exists_eq_left', eval]
    exact g _ r.one Y _

/-- A single oracle and a single standard template implement the operation
on all inputs and on arbitrary previous predicates. -/
theorem compile (p : Op C) (A : C.Num → Prop) (a : Numeric C [N] fun e => A e.2) :
    ∃ (B : C.Num → Prop) (q : Expr), (Numeric C [N] fun e => B e.2) ∧
      (∀ z, B (C.pair C.zero z) ↔ A z) ∧
      ∀ (Y : C.Num → Prop) z, C.run B Y q (C.pair C.zero z) ↔
        p.eval (fun w => Y (C.pair C.zero w)) z := by
  obtain ⟨B,b,f⟩ := p.compile_aux
  obtain ⟨q,g⟩ := f (fun t => .pair (.num 1) t)
  refine ⟨_,.atArg (.right .arg) q,fork_numeric a b,fork_zero A B,fun Y z => ?_⟩
  rw [Frame.run,C.value_right,C.value_arg,C.right_pair]
  exact g _ (fun t z => by rw [C.value_pair,C.value_num,fork_one]) Y z

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
