module

public import Idempotent_Ultrafilters.FragmentZfReflection
public import Idempotent_Ultrafilters.MixedDomainArithmetic

/-! # Reflection of the arithmetic needed for a mixed definition -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

open ForcingName RelativeL

variable {M : Set V} {W A : Family} {D : V}

open Fragment

theorem layered (w : FreeOn (reals M) W)
    (tr : D.IsTransitive) (a : ∀ i, nat i ∈ D) :
    (layer M (family W) D).IsTransitive := by
  intro x mx z mz
  have nums (i) : nat i ∈ layer M (family W) D :=
    ZFSet.mem_union.mpr (.inl (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _ (a i))))
  rcases ZFSet.mem_union.mp mx with e|e
  · rcases ZFSet.mem_insert_iff.mp e with rfl|e
    · obtain ⟨X,m,rfl⟩ := mem_family_iff.mp mz
      exact ZFSet.mem_union.mpr (.inr (mem_family.mpr (w.subset m)))
    apply ZFSet.mem_union.mpr
    apply Or.inl
    apply ZFSet.mem_insert_of_mem
    apply ZFSet.mem_insert_of_mem
    rcases ZFSet.mem_insert_iff.mp e with rfl|m
    · exact mz
    · exact tr.mem_trans mz m
  · obtain ⟨i,rfl⟩ := mem_omega.mp ((mem_internal_power.mp e).2 mz)
    exact nums i

def Described (M : Set V) (w x : V) : Prop :=
  ∃ D ∈ M, SmallSet M D ∧ D.IsTransitive ∧ (∀ i, nat i ∈ D) ∧
    Defines (layer M w D) x

theorem uniform_layer (h : TransitiveZF M) :
    ∃ D ∈ M, SmallSet M D ∧ D.IsTransitive ∧ (∀ i, nat i ∈ D) ∧
      ∀ W : Mixed.Family, family W ∈ M → Mixed.FreeOn (reals M) W →
        ∀ A : Mixed.Family, A ⊆ reals M →
          (Defines (layer M (family W) D) (family A) ↔ Mixed.DefinableOn (reals M) W A) := by
  obtain ⟨D,md,s,t,n,p⟩ := reflect_small_zf h fragment_arithmetic
  refine ⟨D,md,s,t,n,fun W mw f A sub => ⟨decode h mw f md s t n sub,?_⟩⟩
  let Y := layer M (family W) D
  have introY {z : V} (hz : z ∈ insert (family W) (insert D D)) : z ∈ Y :=
    ZFSet.mem_union.mpr (.inl hz)
  have inc : D ⊆ Y :=
    fun _ hz => introY (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _ hz))
  have d : D ∈ Y := introY (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _))
  obtain ⟨plus,times⟩ := p Y (fun _ mz => inc mz) ⟨_,d,rfl⟩
  have my := layer_mem h mw md
  have r (x : V) : x ∈ Y ∧ x ⊆ ZFSet.omega ↔ ∃ X ∈ reals M, real X = x := by
    rw [← mem_family_iff,mem_internal_power]
    refine ⟨fun e => ⟨h.transitive my e.1,e.2⟩,fun e => ?_⟩
    exact ⟨ZFSet.mem_union.mpr (.inr (mem_internal_power.mpr e)),e.2⟩
  have om : ZFSet.omega ∈ Y :=
    ZFSet.mem_union.mpr (.inr (mem_internal_power.mpr ⟨h.infinity,fun _ e => e⟩))
  exact forward r (fun i => inc (n i)) om (introY (ZFSet.mem_insert _ _))
    plus times (layered f t n)

theorem described_iff_zf (h : TransitiveZF M) (mw : family W ∈ M)
    (w : Mixed.FreeOn (reals M) W) (sub : A ⊆ reals M) :
    Described M (family W) (family A) ↔ Mixed.DefinableOn (reals M) W A := by
  constructor
  · rintro ⟨D,md,s,t,n,d⟩
    exact decode h mw w md s t n sub d
  · obtain ⟨D,md,s,t,n,p⟩ := uniform_layer h
    exact fun e => ⟨D,md,s,t,n,(p W mw w A sub).mpr e⟩

theorem described_iff (h : TransitiveZF M) (dc : DependentChoice M)
    (mw : family W ∈ M) (w : FreeOn (reals M) W) (sub : A ⊆ reals M) :
    Described M (family W) (family A) ↔ DefinableOn (reals M) W A := by
  let _ := dc
  exact described_iff_zf h mw w sub

end Idempotent_Ultrafilters.Universe.MixedDomain
