module

public import Idempotent_Ultrafilters.FcElementaryComprehension

/-! # Deriving induction from coded predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Term Search

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form (N::Γ)}

def inductionScheme (p : Form (N::Γ)) : Form Γ :=
  .imp (p.inst zero) (.imp (.all N (.imp p (p.subst advance))) (.all N p))

private theorem progress {q : Form (N::Γ)} (h : BasicProof (up H N) q) :
    BasicProof (up H N) (q.subst advance) := by
  have d := h.subst advance
  have e : (up H N).map (fun g => g.subst advance) = up H N := by
    simp only [up,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro f _
    rw [Form.wk,Form.subst_subst]
    rfl
  rwa [e] at d

theorem induction_of_test (x : Term (N::Γ) N)
    (e : BasicProof H (.all N ((isZero x).iff p))) :
    BasicProof H (inductionScheme p) := by
  apply Proof.intro
  apply Proof.intro
  let L := Form.all N (.imp p (p.subst advance)) :: p.inst zero :: H
  have d : BasicProof L (.all N ((isZero x).iff p)) := e.add.add
  have step : BasicProof (up L N) (.imp p (p.subst advance)) := Proof.atNew first
  have t : BasicProof L (.all N (isZero x)) := by
    apply Proof.induction _ (.inr (.matrix (.eq _ _)))
    · exact .mp (d.spec zero).right (Proof.add first)
    · exact .mp (progress d.atNew).right.add (.mp step.add (.mp d.atNew.left.add first))
  exact .gen (.mp d.atNew.left t.atNew)

theorem induction_of_code (d : HasCode H p) : BasicProof H (inductionScheme p) := by
  apply Proof.obtain d
  have e : (inductionScheme p).wk = inductionScheme (next p) := by
    simp only [inductionScheme,Form.wk,Form.subst,Form.inst_subst,Form.advance_subst,next]
    rfl
  rw [e]
  exact induction_of_test _ first

theorem arithmetic_induction (eq : Compares H) (pos : BasicProof H positions)
    (proj : BasicProof H projection) (hp : Elementary p) :
    BasicProof H (inductionScheme p) :=
  induction_of_code (arithmetic_code eq pos proj hp)

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
