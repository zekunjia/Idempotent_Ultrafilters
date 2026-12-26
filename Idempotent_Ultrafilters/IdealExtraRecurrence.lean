module

public import Idempotent_Ultrafilters.IdealDecide
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# From positive sections to positive return sections

A numerical mask represents nonempty finite sets by the positive
integers. For the section hypothesis it suffices to consider masks
omitting zero. Refining to a maximum cylinder modulo the ideal ensures
that the section outside the original mask is small.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.EndpointIdeal

open Set Binary ForcingName

variable {M : Set V} {J : Mixed.Family}

theorem of_weak (h : TransitiveZF M)
    (internal : family J ∈ M) (subset : J ⊆ reals M)
    (down : ∀ A ∈ reals M, ∀ B ∈ J, A ⊆ B → A ∈ J)
    (union : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J)
    (finite : ∀ C ∈ reals M, high ⁻¹' C ∈ J ↔ C.Finite)
    (agree : ∀ C ∈ reals M, symmDiff (high ⁻¹' C) (low ⁻¹' C) ∈ J)
    (basis : ∀ A ∈ reals M, A ∉ J → ∃ C ∈ reals M, C.Infinite ∧ (high ⁻¹' C) \ A ∈ J)
    (recur : ∀ D ∈ reals M, 0 ∉ D → D ∉ J → ∃ s ∈ D, blockSection D s ∉ J) :
    EndpointIdeal M J := by
  refine ⟨internal,subset,(finite ∅ (empty_real h)).mpr finite_empty,
    fun e => infinite_univ ((finite univ (univ_real h)).mp e),down,union,finite,agree,basis,?_⟩
  intro A ha pos
  obtain ⟨C,hc,ci,err⟩ := basis A ha pos
  let B := C \ {0}
  have hb := diff_real h hc (Two.finite_real h (finite_singleton 0))
  have mb := preimage_real h (high_mem h) hb
  let D := (high ⁻¹' B) ∩ A
  have md : D ∈ reals M := inter_mem_reals h mb ha
  have nz : 0 ∉ D := fun e => e.1.2 (show high 0 = 0 by simp [high])
  have pd : D ∉ J := by
    intro small
    apply (ci.sdiff (finite_singleton 0))
    apply (finite B hb).mp
    apply down _ mb _ (union _ small _ err)
    intro i hi
    by_cases ha' : i ∈ A
    · exact Or.inl ⟨hi,ha'⟩
    exact Or.inr ⟨hi.1,ha'⟩
  obtain ⟨s,hs,ps⟩ := recur D md nz pd
  have s0 : s ≠ 0 := fun e => nz (e ▸ hs)
  refine ⟨s,hs.2,Nat.pos_of_ne_zero s0,inter_mem_reals h ha (block_real h ha s),?_⟩
  intro small
  apply ps
  apply down _ (block_real h md s) _ (union _ small _ err)
  rintro t ⟨ht,hadd⟩
  by_cases ht' : t ∈ A
  · exact Or.inl ⟨ht',ht,hadd.2⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    simp [low] at ht
  have e := (split_add s0 t0 ((pow_dvd_iff t0).mpr ht)).2
  exact Or.inr ⟨show high t ∈ C from e ▸ (show high (t+s) ∈ C from hadd.1.1),ht'⟩

end Idempotent_Ultrafilters.Universe.EndpointIdeal
