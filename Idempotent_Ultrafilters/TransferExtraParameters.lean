module

public import Idempotent_Ultrafilters.TransferExtraSubset
public import Idempotent_Ultrafilters.OrdinalRealLift

/-! # Two-real seeds and defining families with an ordinal and a real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {W U : Set V} {X Y : Set ℕ}

theorem SeedCode.unzip_mem (h : TransitiveZF W) (m : zip X Y ∈ reals W) :
    X ∈ reals W ∧ Y ∈ reals W := by
  have t : RealTerm W (fun _ : Env 1 => zip X Y) := Term.param m
  have i := (first W 0).num h
  have j := plus h i i
  have x := realAbstraction h (fun _ : Env 0 => fun n => n ∈ X)
    ((FilterTest.digit j t).congr fun _ _ => zip_even X Y _)
  have y := realAbstraction h (fun _ : Env 0 => fun n => n ∈ Y)
    ((FilterTest.digit (Number.succ j h) t).congr fun _ _ => zip_odd X Y _)
  exact ⟨x.closed Fin.elim0 (fun i => Fin.elim0 i),y.closed Fin.elim0 (fun i => Fin.elim0 i)⟩

namespace RelativeL

noncomputable def overPair (W : Set V) (X Y : Set ℕ) :=
  overSubset W ZFSet.omega (real (SeedCode.zip X Y))

theorem overPair_absolute (hw : TransitiveZF W) (hu : TransitiveZF U)
    (sub : U ⊆ W) (ord : ∀ a ∈ W, a.IsOrdinal → a ∈ U)
    (mx : X ∈ reals U) (my : Y ∈ reals U) :
    overPair W X Y = overPair U X Y := by
  have mb := SeedCode.zip_mem hu mx my
  exact overSubset_absolute hw hu hw.infinity omega_ordinal hu.infinity omega_ordinal
    (sub mb) mb (real_subset_omega _) (real_subset_omega _)
    (fun a oa => ⟨fun ma => ord a ma oa,fun ma => sub ma⟩)

theorem overPair_reals (hw : TransitiveZF W) (mx : X ∈ reals W) (my : Y ∈ reals W) :
    X ∈ reals (overPair W X Y) ∧ Y ∈ reals (overPair W X Y) :=
  SeedCode.unzip_mem
    (overSubset_zf hw hw.infinity omega_ordinal (SeedCode.zip_mem hw mx my) (real_subset_omega _))
    (subset_parameter hw omega_ordinal (real_subset_omega _))

/-- One formula works simultaneously for *all* families of the least
real model. Its first coordinate is the prospective member. -/
theorem membership_formula (hw : TransitiveZF W) :
    ∃ φ : Formula 3, ∀ C ∈ overReals W, ∃ z ∈ reals W, ∃ δ ∈ W, δ.IsOrdinal ∧
      ∀ a ∈ W, (a ∈ C ↔ φ.sat W (Fin.cons a (args δ (real z)))) := by
  have n := least_reals hw
  obtain ⟨f,sur⟩ := n.class_map
  obtain ⟨g,lift⟩ := ClassMap.lift hw (N := overReals W) rfl ∅ f
  have t := g.expr (top W ∅ 0).weaken.weaken (top W ∅ 1).weaken
  obtain ⟨φ,test⟩ := ParameterPack.parameterFree ((top W ∅ 2).mem t)
  refine ⟨φ,fun C mc => ?_⟩
  obtain ⟨δ,md,od,x,mx,val⟩ := sur C mc
  obtain ⟨z,mz,rfl⟩ := mem_family_iff.mp mx
  have e : g.act δ (real z) = C := (lift δ md _ mz).trans val
  refine ⟨z,n.sub mz,δ,n.sub md,od,fun a ma => ?_⟩
  have v : ∀ i, (Fin.cons a (args δ (real z)) : Env 3) i ∈ W :=
    Definable.cons_mem ma (Definable.cons_mem (n.sub mz) (fun _ => n.sub md))
  rw [← test _ v]
  change a ∈ C ↔ a ∈ g.act δ (real z)
  rw [e]

end RelativeL
end Idempotent_Ultrafilters.Universe
