module

public import Idempotent_Ultrafilters.CompareFamilies
public import Idempotent_Ultrafilters.CompareCylinder
public import Idempotent_Ultrafilters.IdealIdempotent

/-! # Decisions on pseudo-intersections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Binary Set

variable {J w : Mixed.Family} {A X Y : Set ℕ}

namespace EndpointIdeal

theorem enlarge (hj : EndpointIdeal M J) (sub : M ⊆ N) (same : reals M = reals N) :
    EndpointIdeal N J where
  internal := sub hj.internal
  subset := same ▸ hj.subset
  empty := hj.empty
  proper := hj.proper
  downward := by rw [← same]; exact hj.downward
  union := hj.union
  finite := by rw [← same]; exact hj.finite
  agree := by rw [← same]; exact hj.agree
  basis := by rw [← same]; exact hj.basis
  step := by rw [← same]; exact hj.step

theorem opposite (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (hx : X ∈ reals M) (hy : Y ∈ reals M)
    (a : Cylinder J A X) (b : Cylinder J Aᶜ Y) : (X ∩ Y).Finite := by
  have hr := inter_mem_reals h hx hy
  apply (hj.finite _ hr).mp
  apply hj.downward _ (preimage_real h (high_mem h) hr) _ (hj.union _ a _ b)
  intro i hi
  by_cases he : i ∈ A
  · exact Or.inr ⟨hi.2,fun e => e he⟩
  · exact Or.inl ⟨hi.1,he⟩

theorem refine_opposite (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (ha : A ∈ reals M) (hx : X ∈ reals M) (px : Pseudo w X) (e : ¬ Cylinder J A X) :
    ∃ Y ∈ reals M, Pseudo w Y ∧ Cylinder J Aᶜ Y := by
  obtain ⟨C,hc,hi,he⟩ := hj.basis _ (diff_real h (preimage_real h (high_mem h) hx) ha) e
  have cx := hj.refines h hc hx he sdiff_subset
  have ps : Pseudo w C := by
    refine ⟨hi,fun B hb => ?_⟩
    apply (cx.union (px.2 _ hb)).subset
    intro j ej
    by_cases m : j ∈ X
    · exact Or.inr ⟨m,ej.2⟩
    · exact Or.inl ⟨ej.1,m⟩
  refine ⟨C,hc,ps,hj.downward _ (diff_real h (preimage_real h (high_mem h) hc)
    (compl_mem_reals h ha)) _ he ?_⟩
  exact fun _ hit => ⟨hit.1,fun z => hit.2 z.2⟩

end EndpointIdeal

end Idempotent_Ultrafilters.Universe
