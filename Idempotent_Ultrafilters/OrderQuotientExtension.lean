module

public import Idempotent_Ultrafilters.OrderQuotientGeneric
public import Idempotent_Ultrafilters.RawReservoir

/-! # Mutual recovery of the generic filters and equality of the full extensions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem factor_extension (h : TransitiveZF M) {H : Set (Factor P)}
    (a : (S.antisymSite h).GroundGeneric H) :
    (S.antisymSite h).ext H = S.ext (project ⁻¹' H) := by
  have b := S.lift_generic h a
  have x := (S.antisymSite h).generic_extension h a
  have y := S.generic_extension h b
  apply Set.Subset.antisymm
  · have sub := S.includes h b.1
    apply (S.antisymSite h).minimal h y sub
    have gen := S.generic_mem h b.1
    let t := ZFSet.range (fun p : (project ⁻¹' H) => S.code p.val)
    have u : Definable (S.ext (project ⁻¹' H)) (fun v : Env 1 => ∃ z ∈ v 0, z ∈ t) :=
      Tower.bex y (first _ 0) (fun _ z => z ∈ t) ((first _ 1).mem (Term.param gen))
    obtain ⟨c,mc,e⟩ := u.separate y (sub (S.labels_mem h))
    suffices c = ZFSet.range (fun p : H => (S.antisymSite h).code p.val) by rwa [← this]
    apply ZFSet.ext
    intro z
    rw [e,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨q,rfl⟩,w,mw,v⟩
      obtain ⟨p,f,rfl⟩ := (S.label_mem q w).mp mw
      obtain ⟨r,g⟩ := ZFSet.mem_range.mp v
      have m : project r.val ∈ H := r.property
      rw [S.inj g,f] at m
      exact ⟨⟨q,m⟩,rfl⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨p,hp⟩ := projects q.val
      exact ⟨⟨q.val,rfl⟩,_,(S.label_mem q.val _).mpr ⟨p,hp,rfl⟩,
        ZFSet.mem_range.mpr ⟨⟨p,show project p ∈ H from hp.symm ▸ q.property⟩,rfl⟩⟩
  · apply S.minimal h x ((S.antisymSite h).includes h a.1)
    have gen := x.unions _ ((S.antisymSite h).generic_mem h a.1)
    convert gen using 1
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,ZFSet.mem_range.mpr ⟨⟨project p.val,p.property⟩,rfl⟩,
        (S.label_mem _ _).mpr ⟨_,rfl,rfl⟩⟩
    · rintro ⟨w,m,v⟩
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp m
      obtain ⟨p,e,rfl⟩ := (S.label_mem q.val _).mp v
      exact ⟨⟨p,show project p ∈ H from e.symm ▸ q.property⟩,rfl⟩

theorem project_extension (h : TransitiveZF M) {G : Set P} (a : S.GroundGeneric G) :
    (S.antisymSite h).ext (project '' G) = S.ext G := by
  rw [S.factor_extension h (S.project_generic h a),saturated a.1]

theorem finite_difference {p q : Reservoir M} :
    project p = project q ↔ (p.val \ q.val).Finite ∧ (q.val \ p.val).Finite :=
  toAntisymmetrization_eq _ _ _

theorem reservoir_factor (h : TransitiveZF M) {G : Set (Reservoir M)} (a : Generic G) :
    ((reservoirSite h).antisymSite h).GroundGeneric (project '' G) ∧
      ((reservoirSite h).antisymSite h).ext (project '' G) = (reservoirSite h).ext G := by
  have d : (reservoirSite h).GroundGeneric G :=
    ⟨a.1,fun t m e => a.2 _ ⟨e,t,m,rfl⟩⟩
  exact ⟨project_generic _ h d,project_extension _ h d⟩

end Idempotent_Ultrafilters.Universe.Site
