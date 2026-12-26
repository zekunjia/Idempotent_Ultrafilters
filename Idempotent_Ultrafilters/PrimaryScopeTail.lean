module

public import Idempotent_Ultrafilters.Category
public import Idempotent_Ultrafilters.PrimaryExtra

/-! # The Baire zero–one law for finite changes of binary sequences -/

@[expose] public section

open Set Filter Topology

namespace Idempotent_Ultrafilters.Cantor

/-- Invariance under changing finitely many bits makes an open approximation
either empty or sufficient to cover the space by finitely many translates. -/
theorem tail_zero_one {H : Set (ℕ → Bool)} (h : BaireMeasurableSet H)
    (ht : ∀ x y : ℕ → Bool, {i | x i ≠ y i}.Finite → (x ∈ H ↔ y ∈ H)) :
    IsMeagre H ∨ H ∈ residual (ℕ → Bool) := by
  classical
  obtain ⟨O,ho,e⟩ := h.residualEq_isOpen
  have he := eventuallyEqSet_iff.mp e
  rcases O.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · left
    exact he.mono fun _ hy => fun hy' => hy.mp hy'
  right
  obtain ⟨_,⟨y,k,rfl⟩,hy,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  rw [← PiNat.mem_cylinder_iff_eq.mp hy] at sub
  let mask := fun u : Fin k → Bool => {i | ∃ hi : i < k, u ⟨i,hi⟩ = true}
  have moved : ∀ᶠ z in residual (ℕ → Bool), ∀ u : Fin k → Bool,
      flip (mask u) 0 z ∈ H ↔ flip (mask u) 0 z ∈ O :=
    eventually_countable_forall.mpr fun u =>
      (tendsto_residual_of_isOpenMap (flipHomeo (mask u) 0).continuous
        (flipHomeo (mask u) 0).isOpenMap).eventually he
  filter_upwards [moved] with z hz
  let u := fun i : Fin k => decide (z i ≠ x i)
  apply (ht z (flip (mask u) 0 z) _).mpr
  · apply (hz u).mpr
    apply sub
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hm : i ∈ mask u ↔ z i ≠ x i := by simp [mask,u,hi]
    simp only [flip, Nat.zero_le, true_and, hm]
    cases z i <;> cases x i <;> rfl
  · apply (finite_Iio k).subset
    intro i hi
    by_contra hn
    have off : i ∉ mask u := fun ⟨a,_⟩ => hn a
    exact hi (by simp [flip,off])

end Idempotent_Ultrafilters.Cantor
