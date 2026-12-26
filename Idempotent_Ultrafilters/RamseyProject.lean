module

public import Idempotent_Ultrafilters.UniverseScatter

/-!
# A common projection on a subreservoir

A neighborhood contact is uniform in the generic filter. Thinning its
centers leaves a single internal map which works for every generic filter
containing the thinned set, whenever the interpreted family is free.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

def Contacts (h : TransitiveZF M) (x : V) (D : Set ℕ) :=
  ∀ C ∈ reals M, C ⊆ D → C.Infinite →
    ∀ G : Set (Reservoir M), Generic G → C ∈ genericFamily G →
      Words.reach (Words.band D) C ∈ readFamily h x G

theorem Contacts.project {h : TransitiveZF M} {x : V} {D r : Set ℕ}
    (ct : Contacts h x D) (hr : r ⊆ D) {g : ℕ → ℕ} (hg : MapCode M g)
    (he : ∀ i ∈ r, ∀ j, Words.band D i j → g j = i)
    {G : Set (Reservoir M)} (hG : Generic G) (hm : r ∈ genericFamily G)
    (hu : Mixed.FreeOn (reals M) (readFamily h x G)) :
    Projection M (readFamily h x G) (genericFamily G) g := by
  have hf := hG.free h
  have pull (A : Set ℕ) (ha : A ∈ reals M) (ha' : A ∈ genericFamily G) :
      g ⁻¹' A ∈ readFamily h x G := by
    have hc := hf.inter hm ha'
    have hi : (r ∩ A).Infinite := by
      obtain ⟨p,_,e⟩ := hc
      exact e ▸ p.inf
    apply hu.upward (ct _ (hf.subset hc) (inter_subset_left.trans hr) hi G hG hc)
      (preimage_real h hg ha)
    rintro j ⟨i,⟨hri,hai⟩,hij⟩
    exact mem_preimage.mpr ((he i hri j hij).symm ▸ hai)
  intro A ha
  refine ⟨fun hy => (hf.either A ha).resolve_right fun hn => hu.empty ?_,pull A ha⟩
  have hc := hu.inter hy (pull Aᶜ (compl_mem_reals h ha) hn)
  simpa using hc

theorem contact_surjection (h : TransitiveZF M) (hc : DependentChoice M) {x : V}
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite) (ct : Contacts h x D) :
    ∃ r ∈ reals M, r ⊆ D ∧ r.Infinite ∧ ∃ g, MapCode M g ∧ Function.Surjective g ∧
      (∀ i, {n | g n = i}.Finite) ∧ ∀ G, Generic G → r ∈ genericFamily G →
        Mixed.FreeOn (reals M) (readFamily h x G) →
          Projection M (readFamily h x G) (genericFamily G) g := by
  obtain ⟨r,hr,hs,hri,g,hg,hsur,hfin,he⟩ := scatter_surjective h hc hd hi
  exact ⟨r,hr,hs,hri,g,hg,hsur,hfin,fun _ => ct.project hs hg he⟩

theorem contact_map (h : TransitiveZF M) (hc : DependentChoice M) {x : V}
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite) (ct : Contacts h x D) :
    ∃ r ∈ reals M, r ⊆ D ∧ r.Infinite ∧ ∃ g, MapCode M g ∧
      (∀ i, {n | g n = i}.Finite) ∧ ∀ G, Generic G → r ∈ genericFamily G →
        Mixed.FreeOn (reals M) (readFamily h x G) →
          Projection M (readFamily h x G) (genericFamily G) g := by
  obtain ⟨r,hr,hs,hri,g,hg,_,hfin,he⟩ := contact_surjection h hc hd hi ct
  exact ⟨r,hr,hs,hri,g,hg,hfin,he⟩

end Idempotent_Ultrafilters.Universe
