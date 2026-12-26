module

public import Idempotent_Ultrafilters.LambdaBareInstance
public import Idempotent_Ultrafilters.LambdaArRows

/-! # Closed arithmetic and external-height tree schemes under recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open CoreSearch

def apart (u : Var Γ F) (p : Form (R::Γ)) : Form Γ :=
  .imp (freeness u) (mismatch u (p.expand defaultExpansion))

theorem apart_unindexed (u : Var Γ F) (p : Form (R::Γ)) : (apart u p).Unindexed := by
  refine ⟨freeness_unindexed u,?_⟩
  simp only [mismatch,binaryTest,mem,Form.iff,Form.or,Form.neg,Form.Unindexed,
    Term.Unindexed,Form.expand_unindexed,true_and]

theorem unindexed_close {p : Form Γ} (h : p.Unindexed) : (close p).Unindexed := by
  induction Γ with
  | nil => exact h
  | cons σ Γ ih => exact ih (p := .all σ p) h

theorem Arithmetic.bare_closed {p : Form (R::Γ)} (a : Arithmetic p) (u : Var Γ F) :
    Bare [] (close (apart u p)) := generalize_all (a.bare u)

def treeApart (k : ℕ) : Form [] :=
  close (apart (Γ := [R,F]) (.succ .zero) (evalAt k (.succ .zero) .zero .zero))

theorem bare_trees (k : ℕ) : Bare [] (treeApart k) :=
  (evalAt_arithmetic (Γ := [R,R,F]) k (.succ .zero) .zero .zero).bare_closed (.succ .zero)

theorem treeApart_unindexed (k : ℕ) : (treeApart k).Unindexed :=
  unindexed_close (apart_unindexed _ _)

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
