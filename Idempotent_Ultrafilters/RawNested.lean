module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.RawReservoir

/-!
# Comparing reservoir extensions of nested grounds

Equality of the real domains identifies the reservoir posets without
changing any condition code. The smaller ground has fewer dense tests,
so the same family is generic there. Equality of valuations follows
directly by induction on the rank of the raw names.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def reservoirEquiv (he : reals M = reals N) : Reservoir M ≃o Reservoir N where
  toFun p := ⟨p.val,he ▸ p.mem,p.inf⟩
  invFun q := ⟨q.val,he.symm ▸ q.mem,q.inf⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem same_value (hM : TransitiveZF M) (hN : TransitiveZF N)
    {H : Set (Reservoir M)} {G : Set (Reservoir N)}
    (e : genericFamily H = genericFamily G) (x : V) :
    (reservoirSite hM).value H x = (reservoirSite hN).value G x := by
  induction x using Site.wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [Site.mem_value,Site.mem_value]
    constructor
    · rintro ⟨p,hp,y,hy,rfl⟩
      have hm : p.val ∈ genericFamily G := e ▸ (show p.val ∈ genericFamily H from ⟨p,hp,rfl⟩)
      obtain ⟨q,hq,eq⟩ := hm
      have he : (reservoirSite hN).code q = (reservoirSite hM).code p := congrArg real eq
      exact ⟨q,hq,y,by rwa [he],(ih y (Site.child_lt (Site.child hy))).symm⟩
    · rintro ⟨q,hq,y,hy,rfl⟩
      have hm : q.val ∈ genericFamily H := e.symm ▸
        (show q.val ∈ genericFamily G from ⟨q,hq,rfl⟩)
      obtain ⟨p,hp,eq⟩ := hm
      have he : (reservoirSite hM).code p = (reservoirSite hN).code q := congrArg real eq
      exact ⟨p,hp,y,by rwa [he],ih y (Site.child_lt (Site.child hy))⟩

theorem nested (hM : TransitiveZF M) (hN : TransitiveZF N)
    (hs : M ⊆ N) (he : reals M = reals N) {G : Set (Reservoir N)} (hg : Generic G) :
    ∃ H : Set (Reservoir M), Generic H ∧ genericFamily H = genericFamily G ∧
      (reservoirSite hM).ext H ⊆ (reservoirSite hN).ext G := by
  let f := reservoirEquiv he
  let H := f ⁻¹' G
  have lift {q : Reservoir N} (hq : q ∈ G) : f.symm q ∈ H := by
    change f (f.symm q) ∈ G
    rwa [f.apply_symm_apply]
  have hf : IsFilter H := by
    constructor
    · obtain ⟨q,hq⟩ := hg.1.inhabited
      exact ⟨_,lift hq⟩
    · exact fun h e => hg.1.upward h (f.monotone e)
    · intro p q hp hq
      obtain ⟨r,hr,a,b⟩ := hg.1.common (show f p ∈ G from hp) (show f q ∈ G from hq)
      exact ⟨f.symm r,lift hr,Reservoir.finite a,Reservoir.finite b⟩
  have hgen : Generic H := by
    apply generic_over hM hf
    intro D hD hd
    have ht : {q : Reservoir N | real q.val ∈ D} ∈ reservoirTests N := by
      refine ⟨fun q => ?_,D,hs hD,rfl⟩
      obtain ⟨p,hp,e⟩ := hd (f.symm q)
      exact ⟨f p,hp,Reservoir.finite e⟩
    obtain ⟨q,hq,hdq⟩ := hg.2 _ ht
    exact ⟨f.symm q,lift hq,hdq⟩
  have eq : genericFamily H = genericFamily G := by
    ext A
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨f.symm q,lift hq,rfl⟩
  refine ⟨H,hgen,eq,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := ((reservoirSite hM).mem_ext H z).mp hz
  exact ((reservoirSite hN).mem_ext G _).mpr ⟨x,hs hx,(same_value hM hN eq x).symm⟩

end Idempotent_Ultrafilters.Universe
