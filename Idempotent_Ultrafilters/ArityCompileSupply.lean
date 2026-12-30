module

public import Idempotent_Ultrafilters.ArityCompilePack

/-!
# Giving each required unary program a temporary real parameter

The substitution covers the old variables and the requested programs.
Conversely every numerical or real variable it supplies is either an
old variable or a closed program. This second direction prevents any
uncontrolled new parameters from surviving in the label term.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity

variable {Γ Δ : Ctx} {S : Finset (PRCode 1)} {ρ : Subst Δ Γ}

structure Supply (S : Finset (PRCode 1)) (ρ : Subst Δ Γ) : Prop where
  old : ∀ {σ} (v : Var Γ σ), ∃ w : Var Δ σ, ρ w = .var v
  programs : ∀ p ∈ S, ∃ w : Var Δ R, ρ w = machine Γ p
  num : ∀ w : Var Δ N, ∃ v : Var Γ N, ρ w = .var v
  real : ∀ w : Var Δ R, (∃ v : Var Γ R, ρ w = .var v) ∨ ∃ p, ρ w = machine Γ p

theorem Supply.lift {σ : Ty} (h : Supply S ρ) : Supply S (Subst.lift (τ := σ) ρ) where
  old := by
    intro t v
    cases v with
    | zero => exact ⟨.zero,rfl⟩
    | succ v =>
      obtain ⟨w,e⟩ := h.old v
      exact ⟨.succ w,by rw [Subst.lift,e]; rfl⟩
  programs p m := by
    obtain ⟨w,e⟩ := h.programs p m
    exact ⟨.succ w,by rw [Subst.lift,e,machine_wk]⟩
  num w := by
    cases w with
    | zero => exact ⟨.zero,rfl⟩
    | succ w =>
      obtain ⟨v,e⟩ := h.num w
      exact ⟨.succ v,by rw [Subst.lift,e]; rfl⟩
  real w := by
    cases w with
    | zero => exact .inl ⟨.zero,rfl⟩
    | succ w =>
      rcases h.real w with ⟨v,e⟩|⟨p,e⟩
      · exact .inl ⟨.succ v,by rw [Subst.lift,e]; rfl⟩
      · exact .inr ⟨p,by rw [Subst.lift,e,machine_wk]⟩

private def push (p : PRCode 1) (ρ : Subst Δ Γ) : Subst (R::Δ) Γ
  | _, .zero => machine Γ p
  | _, .succ v => ρ v

theorem available (S : Finset (PRCode 1)) (Γ : Ctx) :
    ∃ Δ : Ctx, ∃ ρ : Subst Δ Γ, Supply S ρ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Γ,Term.var,fun v => ⟨v,rfl⟩,?_,fun v => ⟨v,rfl⟩,fun v => .inl ⟨v,rfl⟩⟩
    simp
  | @insert p S _ ih =>
    obtain ⟨Δ,ρ,h⟩ := ih
    refine ⟨R::Δ,push p ρ,?_⟩
    constructor
    · intro σ v
      obtain ⟨w,e⟩ := h.old v
      exact ⟨.succ w,e⟩
    · intro q m
      rcases Finset.mem_insert.mp m with rfl|a
      · exact ⟨.zero,rfl⟩
      obtain ⟨w,e⟩ := h.programs q a
      exact ⟨.succ w,e⟩
    · intro v
      cases v with
      | succ w => exact h.num w
    · intro v
      cases v with
      | zero => exact .inr ⟨p,rfl⟩
      | succ w => exact h.real w

theorem Supply.specialize (h : Supply S ρ) {t : Term Δ N} (a : ArTerm t) :
    VectorTerm (t.subst ρ) := by
  induction a with
  | var v =>
    obtain ⟨w,e⟩ := h.num v
    rw [Term.subst,e]
    exact .var _
  | zero => exact .zero
  | succ _ i => exact .succ i
  | prim d _ i => exact .prim d i
  | bin d _ _ i j => exact .bin d i j
  | @read v t _ i =>
    rw [Term.subst,Term.subst]
    rcases h.real v with ⟨w,e⟩|⟨p,e⟩
    · rw [e]
      exact .read w i
    · rw [e]
      exact .call p (x := fun _ => t.subst ρ) (fun _ => i)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity
