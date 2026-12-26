module

public import Idempotent_Ultrafilters.UniverseNice

/-! # A hereditary domain with all ground objects, all real tables and the generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

noncomputable def added (M : Set V) : Name (Reservoir M) :=
  Name.groundGeneric fun p => real p.val

noncomputable def seed (M : Set V) : Set (Name (Reservoir M)) :=
  (Name.ground _ '' M ∪ Bits.name M '' M) ∪ {added M}

variable {M : Set V}

theorem seed_countable (hm : M.Countable) : (seed M).Countable :=
  ((hm.image _).union (hm.image _)).union (countable_singleton _)

theorem seed_hereditary (h : TransitiveZF M) : Hereditary (seed M) := by
  rintro _ ((⟨x,hx,rfl⟩ | ⟨t,_,rfl⟩) | e) i
  · obtain ⟨y,hy,he⟩ := Name.ground_child x i
    exact Or.inl (Or.inl ⟨y,h.transitive hx hy,he.symm⟩)
  · exact Or.inl (Or.inl ⟨_,nat_mem_model h i.1,rfl⟩)
  · obtain rfl := mem_singleton_iff.mp e
    exact Or.inl (Or.inl ⟨_,i.mem,rfl⟩)

theorem forces_ground (h : TransitiveZF M) (hm : M.Countable) {x : V}
    (hx : x ∈ M) (n : ℕ) (p : Reservoir M) :
    ((Name.ground _ (nat n)).membership (Name.ground _ x)).forces p ↔ nat n ∈ x := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  let a : Assertion (Reservoir M) := (Name.ground _ (nat n)).membership (Name.ground _ x)
  have ha : a.Small := Name.HC.membership_small
    (Name.ground_hc h hm (nat_mem_model h n)) (Name.ground_hc h hm hx)
  rw [ha.forces_iff p]
  constructor
  · intro he
    obtain ⟨G,hg,hp,hc⟩ := exists_filter p ha a.dense
    simpa only [a,Name.holds_membership,Name.val_ground hg.inhabited] using he G hg hp hc
  · intro he G hg _ _
    simpa only [a,Name.holds_membership,Name.val_ground hg.inhabited] using he

theorem not_forces_added (h : TransitiveZF M) (hm : M.Countable)
    (n : ℕ) (p : Reservoir M) :
    ¬ ((Name.ground _ (nat n)).membership (added M)).forces p := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  let a := (Name.ground _ (nat n)).membership (added M)
  have hf : (added M).HC := by
    rw [added,Name.groundGeneric,Name.HC]
    exact ⟨inferInstance,fun i => Name.ground_hc h hm i.mem⟩
  have ha : a.Small := Name.HC.membership_small
    (Name.ground_hc h hm (nat_mem_model h n)) hf
  intro hp
  obtain ⟨G,hg,he,hc⟩ := exists_filter p ha a.dense
  have hh := (ha.forces_iff p).mp hp G hg he hc
  simp only [a,Name.holds_membership,added,Name.val_ground hg.inhabited,
    Name.val_groundGeneric hg.inhabited,ZFSet.mem_range] at hh
  obtain ⟨q,hq⟩ := hh
  apply q.val.inf
  apply (finite_Iio n).subset
  intro i hi
  have ht : nat i ∈ real q.val.val := mem_real.mpr hi
  rw [hq] at ht
  exact nat_mem.mp ht

theorem seed_names (h : TransitiveZF M) (hm : M.Countable) : RealNames M (seed M) := by
  refine ⟨fun _ hx => Or.inl (Or.inl ⟨_,hx,rfl⟩),Or.inr rfl,?_⟩
  rintro _ ((⟨x,hx,rfl⟩ | ⟨t,ht,rfl⟩) | e)
  · obtain ⟨u,hu,he⟩ := encodeTable h (fun n _ => nat n ∈ x)
      (((first M 1).num h).mem (Term.param hx))
    exact ⟨u,hu,fun n p => (he n _ p.mem).trans (forces_ground h hm hx n p).symm⟩
  · obtain ⟨u,hu,he⟩ := encodeTable h (Bits.Regular M t)
      (Bits.regular_def h ht ((first M 1).num h) ((Term.var M (1 : Fin 2)).toReal h))
    exact ⟨u,hu,fun n p => (he n _ p.mem).trans (Bits.forces_name h hm t n p).symm⟩
  · obtain rfl := mem_singleton_iff.mp e
    exact ⟨∅,h.empty,fun n p =>
      ⟨fun he => (ZFSet.notMem_empty _ he).elim,fun he => (not_forces_added h hm n p he).elim⟩⟩

open ForcingName.Formula

/-- This is a transitive evaluation domain. No ZF closure of this domain
is claimed: it contains only the ground objects and one new family. -/
theorem seed_value (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) :
    model (seed M) G = insert (family (genericFamily G)) M := by
  have hr := seed_names h hm
  apply Subset.antisymm
  · rintro _ ⟨_,((⟨x,hx,rfl⟩ | ⟨t,ht,rfl⟩) | e),rfl⟩
    · exact Or.inr (by simpa only [Name.val_ground hg.1.inhabited] using hx)
    · exact Or.inr (by simpa only [Bits.val_name _ hg.1.inhabited] using
        (mem_reals.mp (Bits.no_new h hc hg ht)))
    · obtain rfl := mem_singleton_iff.mp e
      left
      dsimp only [added]
      rw [Name.val_groundGeneric hg.1.inhabited]
      ext z
      rw [ZFSet.mem_range,mem_family_iff]
      exact ⟨fun ⟨p,he⟩ => ⟨_,⟨p.val,p.property,rfl⟩,he⟩,
        fun ⟨_,⟨p,hp,rfl⟩,he⟩ => ⟨⟨p,hp⟩,he⟩⟩
  · exact insert_subset (hr.adds hg) (hr.includes hg)

end Idempotent_Ultrafilters.Universe
