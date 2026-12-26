module

public import Idempotent_Ultrafilters.FcSuffix
public import Idempotent_Ultrafilters.FcRequests

/-!
# Consistency-preserving extensions of combinator worlds

A request applies whenever its original context embeds as a suffix.
A context not yet available can be skipped, since requests recur.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ : Ty} {rules : ArithmeticRules} {W U Z : World rules}

structure Extends (W U : World rules) where
  inc : Suffix W.ctx U.ctx
  sub : ∀ p ∈ W.hyp, p.subst inc.sub ∈ U.hyp

def Extends.refl (W : World rules) : Extends W W :=
  ⟨.refl,fun p hp => by simpa only [Suffix.sub,Form.subst_id]⟩

def Extends.trans (a : Extends W U) (b : Extends U Z) : Extends W Z where
  inc := a.inc.trans b.inc
  sub := fun p hp => by
    rw [← Suffix.form_trans]
    exact b.sub _ (a.sub p hp)

def Serves (W : World rules) : Request → Prop
  | .inl ⟨_,p⟩ => ∀ i : Suffix _ W.ctx, Decides rules W.hyp (p.subst i.sub)
  | .inr ⟨_,_,p⟩ => ∀ i : Suffix _ W.ctx, Answers rules W.hyp (p.subst (lift i.sub))

theorem decide (W : World rules) (p : Form Γ) :
    ∃ U, Nonempty (Extends W U) ∧ Serves U (.inl ⟨Γ,p⟩) := by
  by_cases h : Nonempty (Suffix Γ W.ctx)
  · obtain ⟨i⟩ := h
    obtain ⟨L,sub,s,d⟩ := decide_one W.safe (p.subst i.sub)
    refine ⟨⟨W.ctx,L,s⟩,⟨⟨.refl,?_⟩⟩,?_⟩
    · intro q hq
      simpa only [Suffix.sub,Form.subst_id] using sub hq
    · intro j
      exact Subsingleton.elim i j ▸ d
  exact ⟨W,⟨.refl _⟩,fun i => (h ⟨i⟩).elim⟩

theorem lift_comp (i : Suffix Γ Δ) (j : Suffix Δ Θ) (p : Form (σ :: Γ)) :
    (p.subst (lift i.sub)).subst (lift j.sub) =
      p.subst (lift (i.trans j).sub) := by
  rw [Form.subst_subst]
  congr 1
  funext t v
  cases v with
  | here => rfl
  | there v => simp only [lift,Term.wk_subst,Suffix.sub_trans]

theorem answer (W : World rules) (p : Form (σ :: Γ)) :
    ∃ U, Nonempty (Extends W U) ∧ Serves U (.inr ⟨Γ,σ,p⟩) := by
  by_cases h : Nonempty (Suffix Γ W.ctx)
  · obtain ⟨i⟩ := h
    let r := p.subst (lift i.sub)
    by_cases d : Proof false W.hyp (Form.ex σ r).neg rules
    · refine ⟨W,⟨.refl _⟩,fun j => Or.inl ?_⟩
      rw [Subsingleton.elim j i]
      exact d
    have s := answer_one r d
    let j : Suffix W.ctx (σ :: W.ctx) := .add .refl σ
    refine ⟨⟨_,_,s⟩,⟨⟨j,?_⟩⟩,?_⟩
    · intro q hq
      simp only [j,Suffix.sub,Term.wk,Term.subst]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem
        (f := fun q : Form W.ctx => q.wk (u := σ)) hq)
    · intro u
      rw [Subsingleton.elim u (i.trans j),← lift_comp]
      simp only [j,Suffix.sub,Term.wk,Term.subst]
      exact answer_fresh r W.hyp
  exact ⟨W,⟨.refl _⟩,fun i => (h ⟨i⟩).elim⟩

theorem service (W : World rules) (r : Request) :
    ∃ U, Nonempty (Extends W U) ∧ Serves U r := by
  rcases r with ⟨Γ,p⟩|⟨Γ,t,p⟩
  · exact decide W p
  · exact answer W p

end Idempotent_Ultrafilters.Higher.Fc.Henkin
