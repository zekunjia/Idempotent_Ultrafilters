module

public import Idempotent_Ultrafilters.LambdaCoreInduction
public import Idempotent_Ultrafilters.LambdaCoreFullInduction
public import Idempotent_Ultrafilters.LambdaLowCore

/-!
# Scalar choice and induction in the three-sort calculus

Only quantifier-free matrices are needed for scalar choice and existential
induction. Under search or freeness one gets induction for all numerical
formulas. The proofs transfer by conservativity without indexed equations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ : Ctx} {p : Form (N::N::Γ)}

theorem induction_local {a : Form (N::Γ)} (h : LocalForm a) :
    LocalForm (inductionScheme a) :=
  ⟨h.subst (Subst.single .zero), ⟨Or.inl rfl,h,h.subst advance⟩, Or.inl rfl,h⟩

theorem bare_scalar_choice (ctx : ∀ t ∈ Γ, Small t) (q : QF p) :
    Derive .recursion [] (choice N p) := by
  have e := qf_local q
  exact conserve ctx (by simp)
    ⟨⟨Or.inl rfl,Or.inl rfl,e⟩,Or.inr (Or.inl rfl),Or.inl rfl,e.subst (choose N)⟩
    (CoreSearch.scalar_choice q)

theorem bare_sigma_induction (ctx : ∀ t ∈ Γ, Small t) (q : QF p) :
    Derive .recursion [] (inductionScheme (.ex N p)) :=
  conserve ctx (by simp) (induction_local ⟨Or.inl rfl,qf_local q⟩)
    (CoreSearch.sigma_induction q)

theorem bare_search_induction (ctx : ∀ t ∈ Γ, Small t) (m : Var Γ F)
    {a : Form (N::Γ)} (h : Numerical a) :
    Derive .recursion [Search.searches m] (inductionScheme a) := by
  refine conserve ctx ?_ (induction_local (numerical_local h))
    (CoreSearch.search_induction (m := m) (List.mem_cons_self ..) h)
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact ⟨Or.inr (Or.inl rfl),⟨Or.inl rfl,trivial⟩,trivial⟩

theorem bare_free_induction (ctx : ∀ t ∈ Γ, Small t) (u : Var Γ F)
    {a : Form (N::Γ)} (h : Numerical a) :
    Derive .recursion [CoreSearch.freeness u] (inductionScheme a) := by
  refine conserve ctx ?_ (induction_local (numerical_local h))
    (CoreSearch.free_induction (u := u) first h)
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact freeness_local u

end Idempotent_Ultrafilters.Higher.Lambda.Low
