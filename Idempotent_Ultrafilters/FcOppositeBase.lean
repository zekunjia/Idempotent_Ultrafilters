module

public import Idempotent_Ultrafilters.FcValues
public import Idempotent_Ultrafilters.FcQuantifiers
public import Idempotent_Ultrafilters.FcLimitRules

/-! # Free functionals and unboundedness in combinator chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Filter

variable {Γ Δ : Ctx}

theorem free_subst (u : Term Γ F) (ρ : Sub Γ Δ) :
    (free u).subst ρ = free (u.subst ρ) := by
  simp only [free, Form.or, Form.neg, mem, isZero, Term.atFun, Form.subst,
    Term.subst, Term.wk_subst, lift]
  rfl

namespace Henkin.Chain

variable {rules : ArithmeticRules}

def Free (C : Chain rules) (u : Elem C F) : Prop :=
  ∃ w : Thread C.tower F, embed C w = u ∧
    C.Holds (Assignment.cons w C.emptyAssignment) (free (.var .here))

variable {C : Chain rules} {u : Elem C F} {x : Elem C R}

theorem free_of_holds {u : Term Γ F} {e : Assignment C.tower Γ}
    (h : C.Holds e (free u)) : C.Free (C.val e u) := by
  refine ⟨e.eval u, rfl, ?_⟩
  filter_upwards [h] with n hn
  rw [free_subst] at hn ⊢
  exact hn

theorem Free.unbounded (h : C.Free u) (hx : apply C 1 N u x = C.zero) (k : C.Num) :
    ∃ i, C.binary Primrec.nat_sub i k ≠ C.zero ∧ apply C 0 N x i = C.zero := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C R x
  obtain ⟨b, rfl⟩ := embed_surjective C N k
  have unb := (holds_and.mp (holds_and.mp (holds_and.mp (holds_and.mp hw).2).2).2).1
  have d := holds_imp.mp (holds_all.mp unb a) (holds_eq.mpr hx)
  obtain ⟨i, hi⟩ := holds_ex.mp (holds_all.mp d b)
  obtain ⟨lt, yes⟩ := holds_and.mp hi
  exact ⟨embed C i, fun he => (holds_neg.mp lt) (holds_eq.mpr he), holds_eq.mp yes⟩

end Henkin.Chain

end Idempotent_Ultrafilters.Higher.Fc
