module

public import Idempotent_Ultrafilters.LambdaSigmaStep

/-! # Induction for existential numerical formulas from quantifier-free induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Henkin Henkin.Chain

/-- Pair the stage with its current witness, select a next witness by
number-to-number choice, and iterate by numerical primitive recursion.
The single induction along this sequence has quantifier-free matrix. -/
theorem sigma_induction {p : Form (N::N::Γ)} (q : QF p) :
    Proves [] (inductionScheme (.ex N p)) := by
  apply complete
  intro C e _
  rw [holds_scheme]
  simp only [instance_ex]
  rintro ⟨a,ha⟩ next
  obtain ⟨g,hg⟩ := select_step q next
  let f := C.recurse a (C.advanceThread g)
  let d : Assignment C.tower (R::Γ) := Assignment.cons (repr C f) e
  have h := (holds_scheme _).mp (proof (e := d) (inductible_scheme (q.subst (choose N)))
    (by simp))
  unfold d at h
  simp only [follow_iff] at h
  have init : apply C f C.zero = a := C.recurse_zero _ _
  have step (i : C.Num) :
      apply C f (C.succ i) = apply C g (C.frame.pair i (apply C f i)) :=
    (C.recurse_succ _ _ i).trans (advanceThread_app _ _ _)
  have all : ∀ i, pairTest e p i (apply C f i) := by
    apply h
    · rwa [init]
    intro i ih
    rw [step]
    exact hg i _ ih
  exact fun i => ⟨_,all i⟩

end Idempotent_Ultrafilters.Higher.Lambda
