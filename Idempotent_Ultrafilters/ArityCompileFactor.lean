module

public import Idempotent_Ultrafilters.ArityCompileSupply

/-!
# Factoring finite-arity calls through unary program variables

The filter of finite supersets is only used to combine the finitely
many independent symbol requirements. The resulting substitution and
formula are fixed before any chain or assignment is chosen.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity

open PRCode.Vocabulary Filter

variable {Γ : Ctx}

def FactorTerm (t : Term Γ N) (S : Finset (PRCode 1)) :=
  ∀ {Δ : Ctx} {ρ : Subst Δ Γ}, Supply S ρ → ∃ b : Term Δ N, ArTerm b ∧
    ∀ C : Chain .recursion, ∀ e : Assignment C.tower Γ,
      C.val e ((b.subst ρ).expand TreeCode.language) = C.val e (t.expand TreeCode.language)

theorem factor_term {t : Term Γ N} (h : VectorTerm t) :
    ∀ᶠ S in atTop, FactorTerm t S := by
  classical
  induction h with
  | var v =>
    filter_upwards with S Δ ρ d
    obtain ⟨w,a⟩ := d.old v
    exact ⟨.var w,.var w,fun C e => by rw [Term.subst,a]⟩
  | zero => exact Eventually.of_forall fun _ _ _ _ => ⟨.zero,.zero,fun _ _ => rfl⟩
  | succ _ i =>
    filter_upwards [i] with S b Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    refine ⟨_,.succ r,fun C e => ?_⟩
    rw [Term.subst,Term.expand,Term.expand,Chain.val_succ,Chain.val_succ,a]
  | prim g _ i =>
    filter_upwards [i] with S b Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    refine ⟨_,.prim g r,fun C e => ?_⟩
    rw [Term.subst,Term.subst,expanded_unary labels,expanded_unary labels,a]
  | bin g _ _ i j =>
    filter_upwards [i,j] with S b c Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    obtain ⟨v,s,f⟩ := c d
    refine ⟨_,.bin g r s,fun C e => ?_⟩
    rw [Term.subst,Term.subst,Term.subst,expanded_binary labels,expanded_binary labels,a,f]
  | read v _ i =>
    filter_upwards [i] with S b Δ ρ d
    obtain ⟨w,z⟩ := d.old v
    obtain ⟨u,r,a⟩ := b d
    refine ⟨_,.read w r,fun C e => ?_⟩
    simp only [Term.subst,z,Term.expand,Chain.val_app,a]
  | @call n p x _ ih =>
    filter_upwards [eventually_all.mpr ih,eventually_ge_atTop ({unary p} : Finset (PRCode 1))]
      with S b m Δ ρ d
    obtain ⟨w,z⟩ := d.programs (unary p) (m (Finset.mem_singleton_self _))
    choose y r a using fun i => b i d
    refine ⟨_,.read w (ar_tuple r),fun C e => ?_⟩
    rw [Term.subst,Term.subst,z,subst_tuple,evaluate,expand_call,PRCode.val_call]
    exact congrArg (C.programs.run p) (funext fun i => a i C e)

def Factor (p : Form Γ) (S : Finset (PRCode 1)) :=
  ∀ {Δ : Ctx} {ρ : Subst Δ Γ}, Supply S ρ → ∃ q : Form Δ, Arithmetic q ∧
    ∀ C : Chain .recursion, ∀ e : Assignment C.tower Γ,
      C.Holds e ((q.subst ρ).expand TreeCode.language) ↔ C.Holds e (p.expand TreeCode.language)

theorem factor {p : Form Γ} (h : VectorArithmetic p) : ∀ᶠ S in atTop, Factor p S := by
  classical
  induction h with
  | eq x y =>
    filter_upwards [factor_term x,factor_term y] with S b c Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    obtain ⟨v,s,f⟩ := c d
    refine ⟨_,.eq r s,fun C e => ?_⟩
    rw [Form.subst,Form.expand,Form.expand,Chain.holds_eq,Chain.holds_eq,a,f]
  | bot => exact Eventually.of_forall fun _ _ _ _ => ⟨.bot,.bot,fun _ _ => Iff.rfl⟩
  | imp _ _ i j =>
    filter_upwards [i,j] with S b c Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    obtain ⟨v,s,f⟩ := c d
    refine ⟨_,.imp r s,fun C e => ?_⟩
    rw [Form.subst,Form.expand,Form.expand,Chain.holds_imp,Chain.holds_imp,a,f]
  | and _ _ i j =>
    filter_upwards [i,j] with S b c Δ ρ d
    obtain ⟨u,r,a⟩ := b d
    obtain ⟨v,s,f⟩ := c d
    refine ⟨_,.and r s,fun C e => ?_⟩
    rw [Form.subst,Form.expand,Form.expand,Chain.holds_and,Chain.holds_and,a,f]
  | all _ i =>
    filter_upwards [i] with S b Δ ρ d
    obtain ⟨u,r,a⟩ := b (d.lift (σ := N))
    refine ⟨_,.all r,fun C e => ?_⟩
    rw [Form.subst,Form.expand,Form.expand,Chain.holds_all,Chain.holds_all]
    exact forall_congr' fun _ => a C _
  | ex _ i =>
    filter_upwards [i] with S b Δ ρ d
    obtain ⟨u,r,a⟩ := b (d.lift (σ := N))
    refine ⟨_,.ex r,fun C e => ?_⟩
    rw [Form.subst,Form.expand,Form.expand,Chain.holds_ex,Chain.holds_ex]
    exact exists_congr fun _ => a C _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity
