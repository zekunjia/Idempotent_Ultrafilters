module

public import Idempotent_Ultrafilters.RelativeLReals
public import Idempotent_Ultrafilters.UniverseProduct

/-!
# The least real model containing a prescribed family of reals

Adjoin the family itself, not merely its members, to the transitive seed
of all reals. The resulting hierarchy has the same reals and ordinals as
the ambient model and is minimal among such inner models with the parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {W M N : Set V} {u : Mixed.Family}

structure LeastFamilyModel (W N : Set V) (u : Mixed.Family) : Prop extends RealModel W N where
  added : family u ∈ N
  least : ∀ A, RealModel W A → family u ∈ A → N ⊆ A

theorem LeastFamilyModel.unique (a : LeastFamilyModel W M u) (b : LeastFamilyModel W N u) :
    M = N :=
  Set.Subset.antisymm (a.least _ b.toRealModel b.added) (b.least _ a.toRealModel a.added)

namespace RelativeL

theorem family_seed_transitive (h : TransitiveZF W) (hu : family u ∈ W) :
    (insert (family u) (family (reals W))).IsTransitive := by
  intro x hx y hy
  apply ZFSet.mem_insert_of_mem
  rcases ZFSet.mem_insert_iff.mp hx with rfl | hr
  · exact family_sub.mpr (domain h hu) hy
  · exact reals_transitive h x hr hy

noncomputable def overFamily (W : Set V) (u : Mixed.Family) :=
  build W (insert (family u) (family (reals W)))

theorem least_family (h : TransitiveZF W) (hu : family u ∈ W) :
    LeastFamilyModel W (overFamily W u) u := by
  have tr := family_seed_transitive h hu
  have mr := insert_mem h hu (reals_mem h)
  have zf := build_zf h mr tr
  have sub := build_sub h mr
  have seed := seed_inside h (insert (family u) (family (reals W)))
  refine ⟨⟨zf,sub,?_,fun a oa => ⟨fun m => sub m,fun m => ordinals h tr m oa⟩⟩,
    zf.transitive seed (ZFSet.mem_insert _ _),?_⟩
  · ext X
    exact ⟨fun mx => sub mx,fun mx => zf.transitive seed
      (ZFSet.mem_insert_of_mem _ (mem_family.mpr mx))⟩
  · intro A n ma
    apply minimal n.zf _ (fun a m oa => (n.ord a oa).mpr m)
    rw [← n.same]
    exact insert_mem n.zf ma (reals_mem n.zf)

end RelativeL

theorem LeastFamilyModel.existsUnique (h : TransitiveZF W) (hu : family u ∈ W) :
    ∃! N, LeastFamilyModel W N u :=
  ⟨_,RelativeL.least_family h hu,fun _ n => n.unique (RelativeL.least_family h hu)⟩

end Idempotent_Ultrafilters.Universe
