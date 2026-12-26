module

public import Idempotent_Ultrafilters.OrdinalOmega
public import Idempotent_Ultrafilters.StrongBound

/-!
# Regularity and the strong limit property from a closed core

The graph of a partial function on a smaller ordinal with values below
the cut belongs to the core. Its values are bounded by the ordinal part
of a transitive container. The ambient power set of a smaller ordinal is
the core power set, hence has a covering map indexed by a core ordinal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InaccessibleCut

open ForcingName

variable {M D : Set V} {K : V}

theorem regular_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    {a f : V} (ha : a ∈ K) (hf : f ∈ M) (hu : Functional f) :
    ∃ b ∈ K, ∀ i ∈ a, ∀ j ∈ K, ZFSet.pair i j ∈ f → j ∈ b := by
  have had := ((e.ordinals a).mp ha).1
  obtain ⟨g,hg,eg⟩ := relation_set h (e.part had) e.height
    (R := fun i j => ZFSet.pair i j ∈ f)
    ((Term.param hf).relation (first M 1) (first M 0).weaken h)
  have sub : g ⊆ f := by
    intro z hz
    obtain ⟨_,_,_,_,p,rfl⟩ := (eg _).mp hz
    exact p
  have core : g ∈ D := by
    apply e.closed _ had _ hg (fun _ _ _ hy hz => hu (sub hy) (sub hz))
    intro z hz
    obtain ⟨i,hi,j,hj,_,rfl⟩ := (eg _).mp hz
    exact ⟨i,hi,j,((e.ordinals j).mp hj).1,rfl⟩
  obtain ⟨T,ht,_,gt,tr⟩ := transitive_container e.core had core
  have ho : (Hierarchy.ordinalPart T).IsOrdinal := by
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_,fun _ hy => (Hierarchy.mem_ordinalPart.mp hy).2⟩
    intro y hy z hz
    obtain ⟨ey,oy⟩ := Hierarchy.mem_ordinalPart.mp hy
    exact Hierarchy.mem_ordinalPart.mpr ⟨tr _ ey _ hz,oy.mem hz⟩
  refine ⟨_,(e.ordinals _).mpr ⟨Hierarchy.ordinalPart_mem e.core ht,ho⟩,?_⟩
  intro i hi j hj he
  have pair := tr g gt _ ((eg _).mpr ⟨i,hi,j,hj,he,rfl⟩)
  have both : ({i,j} : V) ∈ T := tr _ pair _ (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact Hierarchy.mem_ordinalPart.mpr
    ⟨tr _ both _ (ZFSet.mem_pair.mpr (Or.inr rfl)),e.ordinal.mem hj⟩

theorem belowSize (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    {X : V} (hx : X ∈ D) : BelowSize M K X := by
  obtain ⟨L,hl,ho⟩ := (e.core_choice h hc).wellOrder e.core hx
  obtain ⟨o,hm,hord,f,hf,hu,cover⟩ := ho.ordinal_cover e.core hx hl
  exact ⟨o,(e.ordinals o).mpr ⟨hm,hord⟩,f,e.part hf,hu,cover⟩

theorem strongLimit (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M) :
    StrongLimit M K := by
  refine ⟨e.height,e.ordinal,(e.ordinals _).mpr ⟨e.core.infinity,omega_ordinal⟩,
    fun _ ha _ hf hu => e.regular_bound h ha hf hu,?_⟩
  intro a ha X _ ex
  obtain ⟨Y,hy,ey⟩ := e.power h ((e.ordinals a).mp ha).1
  have eq : X = Y := ZFSet.ext fun z => (ex z).trans (ey z).symm
  exact e.belowSize h hc (eq.symm ▸ hy)

end Idempotent_Ultrafilters.Universe.InaccessibleCut
