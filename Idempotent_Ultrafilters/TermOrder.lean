module

public import Idempotent_Ultrafilters.Profile
public import Mathlib.Order.Extension.Well
public import Mathlib.Data.ZMod.Basic

/-! # A well-order of tests and the translation group -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

def Term.Sub (s t : Term) : Prop := ∃ n, t.child n = some s

instance : WellFounded Term.Sub := by
  constructor
  refine Term.rec (motive_1 := fun t => Acc Term.Sub t)
    (motive_2 := fun o => ∀ s, o = some s → Acc Term.Sub s) ?_ ?_ ?_
  · intro f hf a ih
    exact Acc.intro _ fun s ⟨n,hn⟩ => ih n s hn
  · intro s h
    contradiction
  · rintro t ht s h
    exact (Option.some.inj h) ▸ ht

noncomputable instance : LinearOrder Term := WellFounded.wellOrderExtension Term.Sub

instance : WellFoundedLT Term := WellFounded.wellOrderExtension.wellFounded_lt Term.Sub

theorem Term.child_lt {t u : Term} {n : ℕ} (h : t.child n = some u) : u < t :=
  Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel (r := Term.Sub) ⟨n,h⟩)

abbrev Shift := Words.Word → ZMod 2

namespace Shift

def mask (g : Shift) (i : Words.Word) := decide (g i = 1)

theorem mask_add (a b : Shift) (i : Words.Word) :
    mask (a + b) i = (mask a i ^^ mask b i) := by
  have h : ∀ x y : ZMod 2, decide (x + y = 1) = (decide (x = 1) ^^ decide (y = 1)) := by decide
  exact h _ _

theorem mask_zero (i : Words.Word) : mask 0 i = false := by
  unfold mask
  simp

theorem exp (a : Shift) : a + a = 0 := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact funext fun i => h (a i)

theorem onto : Function.Surjective mask := by
  intro a
  refine ⟨fun i => if a i then 1 else 0,?_⟩
  funext i
  cases h : a i <;> simp [mask,h]

end Shift

end Idempotent_Ultrafilters.Law
