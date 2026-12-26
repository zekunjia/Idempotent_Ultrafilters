module

public import Idempotent_Ultrafilters.FcTrees
public import Idempotent_Ultrafilters.FcTruth

/-!
# Syntactic counterexamples for degree-two combinator arithmetic

The counterstructure uses standard numbers, jointly recursive numerical
functions and full spaces at degree two. Arithmetic instances require
derivations from primitive equations. Since symbols are indexed by
functions extensionally, `Pure.derive` makes every true universal identity
between pure primitive recursive expressions admissible.
The negative conclusions are about the explicitly defined deduction rules;
they do not require a conservativity theorem about stronger type theories.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ : Ctx} {H : List (Form Γ)}

theorem qfac (p : Form (N :: R :: Γ)) (h : QF p) : Proves H (choice 1 p) :=
  .ac p (.inr h)

theorem induction_rule (p : Form (N::Γ)) (h : Inductible p)
    (h₀ : Proves H (p.inst (.num 0))) (hs : Proves (p::up H N) (p.subst advance)) :
    Proves H (.all N p) :=
  .induction p (.inr h) h₀ hs

theorem weak_sound {p : Form Γ} (d : Proves H p) (e : Env Γ) (h : Models e H) :
    p.holds e := d.sound e h

theorem scalar_failure :
    QF scalarMatrix ∧ ¬ Proves [] (.all F (choice 0 scalarMatrix)) :=
  ⟨.eq _ _,fun d => no_scalar_choice d.widen⟩

theorem arithmetic_failure :
    ∃ p : Form [R], Elementary p ∧ ¬ Proves [] (instanceArithmetic p) := by
  obtain ⟨p,hp,hd⟩ := no_arithmetic_disagreement
  exact ⟨p,hp,fun d => hd d.widen⟩

theorem tree_failure :
    ∃ k : ℕ, ¬ Proves [] (instanceTree k) := by
  obtain ⟨k,hk⟩ := no_tree_disagreement
  exact ⟨k,fun d => hk d.widen⟩

theorem truth_failure : ¬ Proves [] (consequence truth) :=
  fun d => no_truth d.widen

theorem closed_under_implication {q : Form []} (h : Proves [] (.imp q truth)) :
    ¬ Proves [] (consequence q) :=
  fun d => no_consequence h.widen d.widen

end Idempotent_Ultrafilters.Higher.Fc
