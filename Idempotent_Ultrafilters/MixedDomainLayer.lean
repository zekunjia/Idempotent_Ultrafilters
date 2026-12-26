module

public import Idempotent_Ultrafilters.MixedDomainDecode
public import Idempotent_Ultrafilters.MixedDomainForward
public import Idempotent_Ultrafilters.CountReflect

/-! # Definable families over a small transitive auxiliary set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

open ForcingName RelativeL

variable {M : Set V} {W A : Family} {D : V}

noncomputable def layer (M : Set V) (w D : V) : V :=
  insert w (insert D D) ∪ family (reals M)

theorem layer_mem (h : TransitiveZF M) {w : V} (mw : w ∈ M) (md : D ∈ M) :
    layer M w D ∈ M :=
  Reflection.union_mem h (insert_mem h mw (insert_mem h md md)) (reals_mem h)

theorem distinct (w : FreeOn (reals M) W) (X : Set ℕ) : family W ≠ real X := by
  intro eq
  have u : real Set.univ = ZFSet.omega := ZFSet.ext fun y => by simp [mem_real_iff,mem_omega]
  have t := mem_family.mpr w.univ
  rw [eq,u] at t
  exact ZFSet.mem_irrefl _ (real_subset_omega X t)

theorem decode (h : TransitiveZF M) (mw : family W ∈ M) (w : FreeOn (reals M) W)
    (md : D ∈ M) (s : SmallSet M D) (tr : D.IsTransitive) (a : ∀ i, nat i ∈ D)
    (sub : A ⊆ reals M) (d : Defines (layer M (family W) D) (family A)) :
    DefinableOn (reals M) W A := by
  let C := insert (family W) (insert D D)
  have c (x) (mx : x ∈ C) (ne : x ≠ family W) (z) (mz : z ∈ x) : z ∈ C := by
    have p := (ZFSet.mem_insert_iff.mp mx).resolve_left ne
    apply ZFSet.mem_insert_of_mem
    apply ZFSet.mem_insert_of_mem
    rcases ZFSet.mem_insert_iff.mp p with rfl|m
    · exact mz
    · exact tr.mem_trans mz m
  have num (i) : nat i ∈ C :=
    ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _ (a i))
  obtain ⟨e,er,idx⟩ := Index.exists_of_small h (insert_mem h mw (insert_mem h md md))
    ((s.insert h md).insert h mw) (ZFSet.mem_insert _ _) (distinct w) c num
  refine idx.decode (Y := layer M (family W) D) ?_ sub d
  intro x
  rw [layer,ZFSet.mem_union,er,mem_family_iff]
  rfl

end Idempotent_Ultrafilters.Universe.MixedDomain
