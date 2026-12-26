module

public import Idempotent_Ultrafilters.CodeName

/-!
# Definable validity relative to an order code

The argument uses only an arbitrary binary relation on numbers. In
particular it does not need a witness that the code is well-founded.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {A : Type} {c : Ctx A} {t u : A → Name ℕ} {r : A → Set ℕ}

theorem D.levels (hr : S c r) (ht : T c t) (hu : T c u) :
    D c fun a => L (r a) (t a).level (u a).level := by
  have h : D c fun a => ∃ i j : ℕ,
      (t a).level = i ∧ (u a).level = j ∧ L (r a) i j := by
    apply D.ex
    apply D.ex
    exact (D.level ht.num.num T.var.num).conj ((D.level hu.num.num T.var).conj
      ((T.var.num.cell T.var).mem hr.num.num))
  exact h.congr fun _ => by simp

theorem D.goodClosed (hr : S c r) {X : A → Set (Name ℕ)} (hX : S c X) :
    D c fun a => GoodClosed (r a) (X a) := by
  unfold GoodClosed
  apply D.conj
  · apply D.all
    apply D.all
    exact (T.base T.var.num T.var).mem hX.num.num
  · apply D.all
    apply D.all
    exact (T.var.num.mem hX.num.num).imp ((T.var.mem hX.num.num).imp
      ((D.levels hr.num.num T.var T.var.num).imp ((T.arg T.var.num T.var).mem hX.num.num)))

theorem D.good (hr : S c r) (ht : T c t) : D c fun a => Good (r a) (t a) := by
  simp only [good_iff]
  apply D.allSet
  exact (D.goodClosed hr.set S.var).imp (ht.set.mem S.var)

end Idempotent_Ultrafilters.Constructible
