module

public import Idempotent_Ultrafilters.ArithmeticBaireLocal
public import Idempotent_Ultrafilters.ArithmeticBaireTree
public import Idempotent_Ultrafilters.ArithmeticBaireQuery

/-! # Three-set codes in the low-sort and combinatory calculi -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

open PRCode PRCode.Vocabulary

def Derived (q p : Form []) : Prop :=
  Strict.Derive [Strict.present q] (Strict.present p) ∧
    SK.Derive [SK.present q] (SK.present p)

theorem translate {p q : Form []} (lp : Low.LocalForm p) (lq : Low.LocalForm q)
    (d : Bare [q.expand language] (p.expand language)) : Derived q p := by
  refine ⟨Strict.normalize (H := [q.expand language]) (p := p.expand language) ?_,SK.compile d⟩
  apply Low.conserve (by simp) _ (lp.expand language) d
  exact fun _ a => List.mem_singleton.mp a ▸ lq.expand language

/-- The only comprehension instance used here projects the zero set
of a type-one parameter along the second coordinate. -/
theorem fixed_codes {p : Form (N::R::Γ)} (a : Arithmetic p) (l : ∀ σ ∈ Γ, Small σ) :
    Derived projection (close (statement p)) :=
  translate (closed_local (Low.arithmetic_local a) l) projection_local
    (fixed_recursion labels_tree.toWordOps a)

private theorem single : ∀ σ ∈ [R], Small σ := by
  intro σ s
  rw [List.mem_singleton] at s
  exact Or.inr (Or.inl s)

theorem internal_codes :
    Derived truthSets (close (statement query)) ∧
      Derived truthSets (close (statement trees)) :=
  ⟨translate (closed_local (p := query) ⟨trivial,Low.satisfied_local _ _ _⟩ single)
    Low.truthSets_local (query_recursion labels_query),
   translate (closed_local (p := trees) (Low.bounded_local _ _ _) single)
    Low.truthSets_local (tree_recursion labels_tree)⟩

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
