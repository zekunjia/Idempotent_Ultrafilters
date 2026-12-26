module

public import Idempotent_Ultrafilters.AnalyticLimit

/-!
# Coordinate trees and the closure under ultrafilter limits

For coordinate leaves the correspondence does not require selectivity.
Selectivity is needed only for reducing arbitrary monotone leaves to
coordinate leaves.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

variable {p u : UF}

/-- Uniform diagonalization at all stems below a given cut, including
stems not contained in the selected set. -/
theorem IsSelective.initial_diagonal (hp : IsSelective p)
    (P : Finset ℕ → Set ℕ) (good : ∀ s, P s ∈ p) :
    ∃ H ∈ p, H ⊆ P ∅ ∧ ∀ i ∈ H, ∀ j ∈ H, i < j →
      ∀ s ⊆ Finset.range (i+1), j ∈ P s := by
  obtain ⟨H,mH,d⟩ := hp.diagonal
    (fun i => {j | ∀ s ∈ (Finset.range (i+1)).powerset, j ∈ P s})
    fun _ => (Filter.eventually_all_finset _).mpr fun s _ => good s
  exact ⟨H ∩ P ∅,Filter.inter_mem mH (good _),Set.inter_subset_right,fun i hi j hj lt s sub =>
    d i hi.1 j hj.1 lt s (Finset.mem_powerset.mpr sub)⟩

def Tree.Coordinate : Tree ℕ → Prop
  | .leaf f _ => ∃ n, ∀ x, f x = x n
  | .node t => ∀ i, (t i).Coordinate

theorem Tree.Coordinate.mono {t : Tree ℕ} (h : t.Coordinate) : t.Mono := by
  induction t with
  | leaf f _ =>
    obtain ⟨n,e⟩ := h
    exact fun x y hxy => by rw [e x,e y]; exact hxy n
  | node _ ih => exact fun i => ih i (h i)

theorem Tree.Coordinate.generated {t : Tree ℕ} (h : t.Coordinate) (p : UF) :
    ∃ u, Generated p u ∧ ∀ a, t.eval p a ↔ supp a ∈ u := by
  induction t with
  | leaf f _ =>
    obtain ⟨n,e⟩ := h
    exact ⟨_,.point n,fun a => by rw [Tree.eval,e]; rfl⟩
  | node t ih =>
    choose f hf eq using fun i => ih i (h i)
    refine ⟨p.bind f,.limit (f := f) (fun _ => Iff.rfl) hf,?_⟩
    intro a
    change {i | (t i).eval p a} ∈ p ↔ {i | supp a ∈ f i} ∈ p
    simp only [eq]

theorem Generated.coordinate (h : Generated p u) :
    ∃ t : Tree ℕ, t.Coordinate ∧ ∀ a, t.eval p a ↔ supp a ∈ u := by
  induction h with
  | point n =>
    exact ⟨.leaf (fun x => x n) (continuous_apply n),⟨n,fun _ => rfl⟩,fun _ => Iff.rfl⟩
  | @limit u f e _ ih =>
    choose t ht eq using ih
    refine ⟨.node t,ht,?_⟩
    intro a
    rw [Tree.eval,e]
    simp only [eq]

theorem generated_iff_coordinate :
    Generated p u ↔ ∃ t : Tree ℕ, t.Coordinate ∧ ∀ a, t.eval p a ↔ supp a ∈ u := by
  refine ⟨Generated.coordinate,?_⟩
  rintro ⟨t,ht,hu⟩
  obtain ⟨v,gv,hv⟩ := ht.generated p
  have e : u = v := by
    apply Ultrafilter.ext
    intro A
    have a : supp (bits A) = A := support_bits A
    rw [← a]
    exact (hu _).symm.trans (hv _)
  exact e.symm ▸ gv

theorem Generated.represented (h : Generated p u) : Represented p u := by
  obtain ⟨t,ht,e⟩ := h.coordinate
  exact ⟨t,ht.mono,e⟩

theorem represented_iff_generated (hp : IsSelective p) : Represented p u ↔ Generated p u :=
  ⟨fun h => h.generated hp,Generated.represented⟩

end Idempotent_Ultrafilters.Selective
