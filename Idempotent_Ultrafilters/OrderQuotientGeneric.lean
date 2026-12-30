module

public import Idempotent_Ultrafilters.OrderQuotientSite
public import Idempotent_Ultrafilters.RawMinimal

/-! # Genericity is invariant under quotienting by mutual refinement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem lift_filter {H : Set (Factor P)} (a : IsFilter H) :
    IsFilter (project ⁻¹' H) where
  inhabited := by
    obtain ⟨x,hx⟩ := a.inhabited
    obtain ⟨p,rfl⟩ := projects x
    exact ⟨p,hx⟩
  upward m d := a.upward m (project_le.mpr d)
  common u v := by
    obtain ⟨x,m,c,d⟩ := a.common u v
    obtain ⟨p,rfl⟩ := projects x
    exact ⟨p,m,project_le.mp c,project_le.mp d⟩

theorem project_filter {G : Set P} (a : IsFilter G) :
    IsFilter (project '' G) where
  inhabited := a.inhabited.image _
  upward := by
    rintro _ q ⟨p,m,rfl⟩ d
    obtain ⟨r,rfl⟩ := projects q
    exact ⟨r,a.upward m (project_le.mp d),rfl⟩
  common := by
    rintro _ _ ⟨p,m,rfl⟩ ⟨q,n,rfl⟩
    obtain ⟨r,t,x,y⟩ := a.common m n
    exact ⟨_,⟨r,t,rfl⟩,project_le.mpr x,project_le.mpr y⟩

theorem saturated {G : Set P} (a : IsFilter G) : project ⁻¹' (project '' G) = G := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro p ⟨q,m,e⟩
  exact a.upward m (project_le.mp e.le)

theorem project_generic (h : TransitiveZF M) {G : Set P} (a : S.GroundGeneric G) :
    (S.antisymSite h).GroundGeneric (project '' G) := by
  refine ⟨project_filter a.1,fun t m d => ?_⟩
  obtain ⟨b,mb,eq⟩ := ((S.block_term h (first M 0)).mem (Term.param m)).separate h S.inside
  have ok (p : P) : S.code p ∈ b ↔ (S.antisymSite h).code (project p) ∈ t := by
    rw [eq,and_iff_right (S.point p)]
    exact iff_of_eq (congrArg (· ∈ t) (S.label_eq p).symm)
  obtain ⟨p,hp,u⟩ := a.2 b mb (by
    intro x
    obtain ⟨q,qm,e⟩ := d (project x)
    obtain ⟨y,rfl⟩ := projects q
    exact ⟨y,(ok y).mpr qm,project_le.mp e⟩)
  exact ⟨_,⟨p,hp,rfl⟩,(ok p).mp u⟩

theorem lift_generic (h : TransitiveZF M) {H : Set (Factor P)}
    (a : (S.antisymSite h).GroundGeneric H) : S.GroundGeneric (project ⁻¹' H) := by
  refine ⟨lift_filter a.1,fun t m d => ?_⟩
  have u : Definable M (fun v : Env 1 => ∃ x ∈ v 0, x ∈ t) :=
    Tower.bex h (first M 0) (fun _ x => x ∈ t) ((first M 1).mem (Term.param m))
  obtain ⟨b,mb,eq⟩ := u.separate h (S.labels_mem h)
  obtain ⟨q,hq,g⟩ := a.2 b mb (by
    intro x
    obtain ⟨p,rfl⟩ := projects x
    obtain ⟨y,my,e⟩ := d p
    refine ⟨project y,(eq _).mpr ⟨ZFSet.mem_range.mpr ⟨_,rfl⟩,S.code y,?_,my⟩,
      project_le.mpr e⟩
    exact (S.label_mem _ _).mpr ⟨y,rfl,rfl⟩)
  obtain ⟨_,x,mx,k⟩ := (eq _).mp g
  obtain ⟨p,rfl,rfl⟩ := (S.label_mem q x).mp mx
  exact ⟨p,hq,k⟩

theorem factor_generic_iff (h : TransitiveZF M) (H : Set (Factor P)) :
    (S.antisymSite h).GroundGeneric H ↔ S.GroundGeneric (project ⁻¹' H) := by
  refine ⟨S.lift_generic h,fun a => ?_⟩
  simpa only [Set.image_preimage_eq _ projects] using S.project_generic h a

end Idempotent_Ultrafilters.Universe.Site
