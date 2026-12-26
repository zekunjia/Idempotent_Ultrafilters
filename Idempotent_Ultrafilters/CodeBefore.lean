module

public import Idempotent_Ultrafilters.CodeWord
public import Idempotent_Ultrafilters.CodeLex

/-!
# Comparing names in a coded order

Only the level part of the comparison uses the supplied order. Lengths
and the formula part of a token are compared in the ordinary order on
the natural numbers. The definition applies even to a malformed code.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {A : Type} {c : Ctx A} {r : A → Set ℕ} {x y : A → Name ℕ}

private theorem D.compare_tokens (hr : S c r) (hx : T c x) (hy : T c y) :
    D c fun a => List.Shortlex (Prod.Lex (L (r a)) (· < ·)) (x a).word (y a).word := by
  have test : D c fun a => ∃ l u : Tokens, (x a).word = l ∧ (y a).word = u ∧
      List.Shortlex (Prod.Lex (L (r a)) (· < ·)) l u := by
    apply D.ex
    apply D.ex
    exact (D.word hx.num.num T.var.num).conj ((D.word hy.num.num T.var).conj
      (D.shortlex hr.num.num T.var.num T.var))
  exact test.congr fun _ => by simp

theorem D.prior (hr : S c r) (hx : T c x) (hy : T c y) :
    D c fun a => Prior (r a) (x a) (y a) := by
  have test : D c fun a => ∃ i j : ℕ, (x a).level = i ∧ (y a).level = j ∧
      (L (r a) i j ∨ (i = j ∧
        List.Shortlex (Prod.Lex (L (r a)) (· < ·)) (x a).word (y a).word)) := by
    apply D.ex
    apply D.ex
    exact (D.level hx.num.num T.var.num).conj ((D.level hy.num.num T.var).conj
      (((T.var.num.cell T.var).mem hr.num.num).disj
        ((T.var.num.eq T.var).conj (D.compare_tokens hr.num.num hx.num.num hy.num.num))))
  exact test.congr fun _ => by simp [Prior]

end Idempotent_Ultrafilters.Constructible
