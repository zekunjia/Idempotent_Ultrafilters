module

public import Idempotent_Ultrafilters.LambdaRequests
public import Idempotent_Ultrafilters.LambdaSuffix

/-! # Extending consistent lists along a context embedding -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {S : Logic} {W U Z : World S}

structure Extends (W U : World S) where
  inc : Suffix W.ctx U.ctx
  sub : ∀ p ∈ W.hyp, p.subst inc.sub ∈ U.hyp

def Extends.refl (W : World S) : Extends W W :=
  ⟨.refl,fun p hp => by simpa only [Suffix.sub,Form.subst_id]⟩

def Extends.trans (a : Extends W U) (b : Extends U Z) : Extends W Z where
  inc := a.inc.trans b.inc
  sub := fun p hp => by
    rw [← Suffix.form_trans]
    exact b.sub _ (a.sub p hp)

def Serves (W : World S) : Request → Prop
  | .inl ⟨_,p⟩ => ∀ i : Suffix _ W.ctx, S.Decides W.hyp (p.subst i.sub)
  | .inr ⟨_,t,p⟩ => S.allow t → ∀ i : Suffix _ W.ctx, S.Answers W.hyp (p.subst (Subst.lift i.sub))

theorem decide (W : World S) (p : Form Γ) :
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

theorem lift_comp (i : Suffix Γ Δ) (j : Suffix Δ Θ) (p : Form (σ::Γ)) :
    (p.subst (Subst.lift i.sub)).subst (Subst.lift j.sub) =
      p.subst (Subst.lift (i.trans j).sub) := by
  rw [Form.subst_subst]
  congr 1
  funext t v
  cases v with
  | zero => rfl
  | succ v =>
    simp only [Subst.lift,Term.wk_subst,Suffix.sub_trans]

theorem answer (W : World S) (p : Form (σ::Γ)) :
    ∃ U, Nonempty (Extends W U) ∧ Serves U (.inr ⟨Γ,σ,p⟩) := by
  by_cases a : S.allow σ
  · by_cases h : Nonempty (Suffix Γ W.ctx)
    · obtain ⟨i⟩ := h
      let r := p.subst (Subst.lift i.sub)
      by_cases d : S.derives W.hyp (Form.ex σ r).neg
      · refine ⟨W,⟨.refl _⟩,fun _ j => Or.inl ?_⟩
        rw [Subsingleton.elim j i]
        exact d
      have s := answer_one a r d
      let j : Suffix W.ctx (σ::W.ctx) := .add .refl σ
      refine ⟨⟨_,_,s⟩,⟨⟨j,?_⟩⟩,?_⟩
      · intro q hq
        simp only [j,Suffix.sub,Term.wk,Term.rename]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem
          (f := fun q : Form W.ctx => q.wk (τ := σ)) hq)
      · intro _ u
        rw [Subsingleton.elim u (i.trans j),← lift_comp]
        simp only [j,Suffix.sub,Term.wk,Term.rename]
        exact answer_fresh S r W.hyp
    exact ⟨W,⟨.refl _⟩,fun _ i => (h ⟨i⟩).elim⟩
  exact ⟨W,⟨.refl _⟩,fun g => (a g).elim⟩

theorem service (W : World S) (r : Request) :
    ∃ U, Nonempty (Extends W U) ∧ Serves U r := by
  rcases r with ⟨Γ,p⟩|⟨Γ,t,p⟩
  · exact decide W p
  · exact answer W p

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
