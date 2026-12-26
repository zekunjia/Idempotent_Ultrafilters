module

public import Idempotent_Ultrafilters.PrimaryGrammarRead

/-!
# Eliminating declarations by simultaneous inlining

The parameter reader is left open so that the same translation works
both for one ordinary parameter and for columns of one joint parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Grammar

variable {r n : ℕ} {k : Kind}

abbrev Reader (r : ℕ) := Fin r → Term → Term

def underStep (s : Fin n → Term) : Fin (n+2) → Term :=
  Fin.cons (.arg 0) (Fin.cons (.arg 1) (fun i => (s i).rename (· + 2)))

def Tree.emit (c : Reader r) : {k : Kind} → {n : ℕ} → Tree r k n → (Fin n → Term) → Term
  | _, _, .zero, _ => .zero
  | _, _, .arg i, s => s i
  | _, _, .succ t, s => .succ (t.emit c s)
  | _, _, .input t, s => .input (t.emit c s)
  | _, _, .param i t, s => c i (t.emit c s)
  | _, _, .define t, s => t.emit c s
  | _, _, .app f g, s => f.emit c (fun i => (g i).emit c s)
  | _, _, .prec f g, s =>
    .iter (f.emit c (Fin.tail s)) (g.emit c (underStep (Fin.tail s))) (s 0)

private theorem shifted (X B : Stream) (i y : ℕ) (w : List ℕ) (t : Term) :
    (t.rename (· + 2)).baire X B (i :: y :: w) = t.baire X B w := by
  rw [← Term.eval_merge,Term.merge_rename,← Term.eval_merge t]
  exact Term.eval_rename _ _ _ (show Embeds (· + 2) w (i :: y :: w) from fun _ => rfl)

theorem underStep_eval (X B : Stream) (i y : ℕ) (w : List ℕ) (s : Fin n → Term) :
    (fun j => (underStep s j).baire X B (i :: y :: w)) =
      Fin.cons i (Fin.cons y (fun j => (s j).baire X B w)) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact shifted X B i y w (s j)

theorem Tree.emit_eval (t : Tree r k n) (c : Reader r)
    (X C : Stream) (B : Parameters r)
    (read : ∀ j t v, (c j t).baire X C v = B j (t.baire X C v))
    (s : Fin n → Term) (w : List ℕ) :
    (t.emit c s).baire X C w = t.eval X B (fun j => (s j).baire X C w) := by
  induction t generalizing w with
  | zero | arg => rfl
  | succ t ih => exact congrArg Nat.succ (ih s w)
  | input t ih => exact congrArg X (ih s w)
  | param j t ih => rw [emit,read,ih]; rfl
  | define t ih => exact ih s w
  | app f g ih jh =>
    rw [emit,ih,eval,compose]
    exact congrArg (f.eval X B) (funext fun j => jh j s w)
  | prec f g ih jh =>
    rw [emit,Term.baire,ih,eval,recursion]
    simp only [jh,underStep_eval]
    rfl

def Tree.inline (t : Tree r k n) (c : Reader r) : Term :=
  t.emit c (fun i => .arg i.val)

theorem Tree.inline_eval (t : Tree r k n) (c : Reader r)
    (X C : Stream) (B : Parameters r)
    (read : ∀ j t v, (c j t).baire X C v = B j (t.baire X C v))
    (v : Fin n → ℕ) :
    (t.inline c).baire X C (List.ofFn v) = t.eval X B v := by
  rw [inline,t.emit_eval c X C B read]
  exact congrArg (t.eval X B) (funext (get_arg v))

def Tree.single (t : Tree 1 k n) : Term := t.inline (fun _ => .param)

theorem Tree.single_eval (t : Tree 1 k n) (X : Stream) (B : Parameters 1) (v : Fin n → ℕ) :
    t.single.baire X (B 0) (List.ofFn v) = t.eval X B v := by
  apply t.inline_eval
  intro j
  fin_cases j
  exact fun _ _ => rfl

theorem relative_iff_term (f : Operation 1 n) :
    Relative 1 f ↔ ∃ t : Term, ∀ X B v, t.baire X (B 0) (List.ofFn v) = f X B v := by
  constructor
  · intro e
    obtain ⟨t,rfl⟩ := e.symbol
    exact ⟨t.single,t.single_eval⟩
  · rintro ⟨t,e⟩
    rw [show f = (fun X B v => t.baire X (B 0) (List.ofFn v)) by
      funext X B v; exact (e X B v).symm]
    exact relative_term t n

end Idempotent_Ultrafilters.Primary.Grammar
