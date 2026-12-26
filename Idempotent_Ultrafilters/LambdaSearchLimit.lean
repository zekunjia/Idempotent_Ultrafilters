module

public import Idempotent_Ultrafilters.LambdaValues
public import Idempotent_Ultrafilters.LambdaInduction

/-!
# Search and induction over the numerical sort of a deciding chain

The witnesses in both statements range over the equality quotient, with
no assumption that its numbers are standard.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ : Ctx}

theorem free_subst (u : Term Γ F) (ρ : Subst Γ Δ) :
    (free u).subst ρ = free (u.subst ρ) := by
  simp only [free, Form.or, Form.neg, mem, greater, Form.subst, Term.subst,
    Term.wk_subst, Subst.lift, bar, cap, sign]
  rfl

theorem inductible_scheme {rules : ArithmeticRules} {p : Form (N :: Γ)} (hp : QF p) :
    Proof false [] (inductionScheme p) rules := by
  apply Proof.intro
  apply Proof.intro
  exact induction_from_test hp (.gen (.conj (.intro first) (.intro first))) first.add first

namespace Henkin.Chain

def Free {rules : ArithmeticRules} (C : Chain rules) (u : Elem C F) : Prop :=
  ∃ w : Thread C.tower F, embed C w = u ∧
    C.Holds (Assignment.cons w (fun v => nomatch v : Assignment C.tower []))
      (free (.var .zero))

theorem free_of_holds {rules : ArithmeticRules} {C : Chain rules}
    {u : Term Γ F} {e : Assignment C.tower Γ}
    (h : C.Holds e (free u)) : C.Free (C.val e u) := by
  refine ⟨e.eval u, rfl, ?_⟩
  filter_upwards [h] with n hn
  rw [free_subst] at hn ⊢
  exact hn

theorem search_witness {rules : ArithmeticRules} {C : Chain rules} {e : Assignment C.tower Γ}
    (d : C.Holds e (.ex F (Search.searches .zero))) :
    ∃ m : Elem C F, ∀ f : Elem C R, (∃ x : C.Num, apply C f x = C.zero) →
      apply C f (apply C m f) = C.zero := by
  obtain ⟨m,hm⟩ := holds_ex.mp d
  refine ⟨embed C m, ?_⟩
  rintro f ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := embed_surjective C R f
  obtain ⟨b, rfl⟩ := embed_surjective C N x
  exact holds_eq.mp (holds_imp.mp (holds_all.mp hm a) (holds_ex.mpr ⟨b, holds_eq.mpr hx⟩))

theorem Free.search {C : Chain} {u : Elem C F} (h : C.Free u) :
    ∃ m : Elem C F, ∀ f : Elem C R, (∃ x : C.Num, apply C f x = C.zero) →
      apply C f (apply C m f) = C.zero := by
  obtain ⟨w, _, hw⟩ := h
  have d : Proves [free (Γ := [F]) (.var .zero)] (.ex F (Search.searches .zero)) :=
    free_search (u := .zero) first
  exact search_witness (holds_imp.mp (proof (.intro d) (by simp)) hw)

theorem real_induction {rules : ArithmeticRules} (C : Chain rules) (f : Elem C R) (hz : apply C f C.zero = C.zero)
    (hs : ∀ x, apply C f x = C.zero → apply C f (C.succ x) = C.zero) :
    ∀ x, apply C f x = C.zero := by
  obtain ⟨a, rfl⟩ := embed_surjective C R f
  let e : Assignment C.tower [R] :=
    Assignment.cons a (fun v => nomatch v : Assignment C.tower [])
  let p : Form [N, R] := .eq (.app (.var (.succ .zero)) (.var .zero)) .zero
  have d : C.Holds e (inductionScheme p) := proof (inductible_scheme (.eq _ _)) (by simp)
  have step : C.Holds e (.all N (.imp p (p.subst advance))) := by
    apply holds_all.mpr
    intro b
    apply holds_imp.mpr
    intro h
    change C.Holds (Assignment.cons b e)
      (.eq (.app (.var (.succ .zero)) (.succ (.var .zero))) .zero)
    rw [holds_eq, val_app, val_succ]
    exact hs (embed C b) (holds_eq.mp h)
  have all := holds_all.mp (holds_imp.mp (holds_imp.mp d (holds_eq.mpr hz)) step)
  intro x
  obtain ⟨b, rfl⟩ := embed_surjective C N x
  exact holds_eq.mp (all b)

end Henkin.Chain

end Idempotent_Ultrafilters.Higher.Lambda
