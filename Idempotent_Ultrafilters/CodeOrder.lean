module

public import Idempotent_Ultrafilters.CodeLogic
public import Idempotent_Ultrafilters.LevelNaturalOrder

/-! # Second-order recognition of well-order codes on the natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {A : Type} {c : Ctx A} {r : A → Set ℕ}

theorem D.natOrder (hr : S c r) : D c fun a => NatOrder (r a) := by
  have test : D c fun a =>
      (∀ i, ¬ L (r a) i i) ∧
      (∀ i j k, L (r a) i j → L (r a) j k → L (r a) i k) ∧
      (∀ i j, L (r a) i j ∨ i = j ∨ L (r a) j i) ∧
      (∀ X : Set ℕ, (∃ i, i ∈ X) → ∃ i ∈ X, ∀ j ∈ X, ¬ L (r a) j i) := by
    apply D.conj
    · apply D.all
      exact ((T.var.cell T.var).mem hr.num).neg
    apply D.conj
    · iterate 3 apply D.all
      exact ((T.var.num.num.cell T.var.num).mem hr.num.num.num).imp
        (((T.var.num.cell T.var).mem hr.num.num.num).imp
          ((T.var.num.num.cell T.var).mem hr.num.num.num))
    apply D.conj
    · iterate 2 apply D.all
      exact ((T.var.num.cell T.var).mem hr.num.num).disj
        ((T.var.num.eq T.var).disj ((T.var.cell T.var.num).mem hr.num.num))
    · apply D.allSet
      apply D.imp
      · apply D.ex
        exact T.var.mem S.var.num
      apply D.ex
      apply D.conj (T.var.mem S.var.num)
      apply D.all
      exact (T.var.mem S.var.num.num).imp ((T.var.cell T.var.num).mem hr.set.num.num).neg
  exact test.congr fun _ => ⟨fun h => ⟨h.irrefl,h.trans,h.trich,h.minimal⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

end Idempotent_Ultrafilters.Constructible
