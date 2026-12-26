module

public import Idempotent_Ultrafilters.UniverseBits
public import Idempotent_Ultrafilters.CanonicalGround

/-! # From atomic forcing tables to preservation of the real domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set ForcingName ForcingName.Formula

variable {M : Set V} {D : Set (Name (Reservoir M))} {G : Set (Reservoir M)}

/-- The ground requirements are all independent of the choice of filter.
Only the forcing tests for membership of a natural number are coded here. -/
structure RealNames (M : Set V) (D : Set (Name (Reservoir M))) : Prop where
  ground : ∀ x ∈ M, Name.ground (Reservoir M) x ∈ D
  filter : Name.groundGeneric (fun p : Reservoir M => real p.val) ∈ D
  atomic : ∀ y ∈ D, ∃ t ∈ M, ∀ (n : ℕ) (p : Reservoir M),
    ZFSet.pair (nat n) (real p.val) ∈ t ↔ ((Name.ground (Reservoir M) (nat n)).membership y).forces p

theorem RealNames.includes (hr : RealNames M D) (hg : Generic G) : M ⊆ model D G :=
  fun x hx => ⟨_,hr.ground _ hx,Name.val_ground hg.1.inhabited x⟩

theorem RealNames.adds (hr : RealNames M D) (hg : Generic G) :
    family (genericFamily G) ∈ model D G := by
  refine ⟨_,hr.filter,?_⟩
  dsimp only
  rw [Name.val_groundGeneric hg.1.inhabited]
  ext z
  rw [ZFSet.mem_range,mem_family_iff]
  exact ⟨fun ⟨p,he⟩ => ⟨_,⟨p.val,p.property,rfl⟩,he⟩,
    fun ⟨_,⟨p,hp,rfl⟩,he⟩ => ⟨⟨p,hp⟩,he⟩⟩

theorem RealNames.read (hr : RealNames M D) (h : TransitiveZF M)
    (hg : Generic G) (hm : Meets G (catalogue D)) {y} (hy : y ∈ D) :
    ∃ t ∈ M, ∀ n, nat n ∈ y.val G ↔ n ∈ Bits.value t G := by
  obtain ⟨t,ht,he⟩ := hr.atomic _ hy
  refine ⟨t,ht,fun n => ?_⟩
  let e : Fin 2 → Name (Reservoir M) := Fin.cons (Name.ground (Reservoir M) (nat n)) (fun _ : Fin 1 => y)
  have hem : ∀ i, e i ∈ D := by
    intro i
    cases i using Fin.cases
    · exact hr.ground _ (nat_mem_model h n)
    · exact hy
  have ht' : (Name.ground (Reservoir M) (nat n)).val G ∈ y.val G ↔
      ∃ p ∈ G, ((Name.ground (Reservoir M) (nat n)).membership y).forces p :=
    Name.membership_truth hg.1 (by
      simpa only [Formula.compile,e,Fin.cons_zero,Fin.cons_succ] using
        (catalogue_meets (φ := .mem 0 (Fin.succ 0)) hm hem))
  rw [Name.val_ground hg.1.inhabited] at ht'
  exact ht'.trans (exists_congr fun p => and_congr_right fun _ => (he n p).symm)

theorem RealNames.same (hr : RealNames M D) (h : TransitiveZF M)
    (hc : DependentChoice M) (hg : Generic G) (hm : Meets G (catalogue D)) :
    reals M = reals (model D G) := by
  refine Subset.antisymm (fun _ ha => hr.includes hg ha) ?_
  intro A ha
  obtain ⟨y,hy,he⟩ := mem_reals.mp ha
  obtain ⟨t,ht,he'⟩ := hr.read h hg hm hy
  have eq : A = Bits.value t G := by
    ext n
    rw [← mem_real,← he,he']
  exact eq.symm ▸ Bits.no_new h hc hg ht

end Idempotent_Ultrafilters.Universe
