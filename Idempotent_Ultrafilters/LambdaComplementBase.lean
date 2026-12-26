module

public import Idempotent_Ultrafilters.LambdaSearchLimit
public import Idempotent_Ultrafilters.LambdaValueOps

/-! # Consequences of the free-ultrafilter formula for quotient elements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {rules : ArithmeticRules} {C : Chain rules} {u : Elem C F} {x y : Elem C R}

theorem Free.unbounded (h : C.Free u) (hx : apply C u x = C.zero) (k : C.Num) :
    ∃ i, C.binary Primrec.nat_sub i k ≠ C.zero ∧ apply C x i = C.zero := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C _ x
  obtain ⟨b, rfl⟩ := embed_surjective C _ k
  have unb := (holds_and.mp (holds_and.mp (holds_and.mp (holds_and.mp hw).2).2).2).1
  have d := holds_imp.mp (holds_all.mp unb a) (holds_eq.mpr hx)
  obtain ⟨i, hi⟩ := holds_ex.mp (holds_all.mp d b)
  obtain ⟨lt, yes⟩ := holds_and.mp hi
  exact ⟨embed C i, fun he => (holds_neg.mp lt) (holds_eq.mpr he), holds_eq.mp yes⟩

theorem Free.intersection (h : C.Free u)
    (hx : apply C u x = C.zero) (hy : apply C u y = C.zero) :
    ∃ z : Elem C R, apply C u z = C.zero ∧
      ∀ i, apply C z i = C.binary Primrec.nat_max (apply C x i) (apply C y i) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C _ x
  obtain ⟨b, rfl⟩ := embed_surjective C _ y
  have both := (holds_and.mp (holds_and.mp (holds_and.mp hw).2).2).1
  have d := holds_imp.mp (holds_imp.mp (holds_all.mp (holds_all.mp both a) b)
    (holds_eq.mpr hx)) (holds_eq.mpr hy)
  have e := holds_eq.mp d
  rw [val_app] at e
  refine ⟨_, e, ?_⟩
  intro i
  obtain ⟨v, rfl⟩ := embed_surjective C _ i
  rw [cap, val_lam]
  rfl

theorem Free.complement (h : C.Free u) (hx : apply C u x ≠ C.zero) :
    ∃ y : Elem C R, apply C u y = C.zero ∧
      ∀ i, apply C y i = C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
        (apply C x i) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C _ x
  have either := holds_or.mp (holds_all.mp (holds_and.mp hw).1 a)
  have e := holds_eq.mp (either.resolve_left fun d => hx (holds_eq.mp d))
  rw [val_app] at e
  refine ⟨_, e, ?_⟩
  intro i
  obtain ⟨v, rfl⟩ := embed_surjective C _ i
  rw [bar, val_lam]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
