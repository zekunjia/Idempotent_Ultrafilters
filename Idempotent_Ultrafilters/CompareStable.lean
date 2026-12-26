module

public import Idempotent_Ultrafilters.CompareSign
public import Idempotent_Ultrafilters.ComparePseudo

/-! # Uniformity of the endpoint decision on all pseudo-intersections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem Intermediate.stable_sign {e : InaccessibleCut M D K} {h : TransitiveZF M}
    (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ J, EndpointIdeal W J → ∀ x ∈ N, ∀ φ : Formula 2,
    (∀ z ∈ W, z ∈ family J ↔ φ.sat W (args x z)) →
    ∀ w, family w ∈ N → Mixed.FreeOn (reals N) w →
    ∀ A ∈ reals N, ∀ X ∈ reals W, Pseudo w X → Cylinder J A X →
    ∀ Y ∈ reals W, Pseudo w Y → Cylinder J A Y := by
  intro W J hj x hx φ he w hw hf A hA X hX px cx Y hY py
  have hw' := (site h e.height).generic_extension h hg
  have hb := m.zf
  have sub := m.sub hg
  by_contra no
  obtain ⟨C,hC,pc,cc⟩ := hj.refine_opposite hw' (sub hA) hY py no
  obtain ⟨u,hu,l,el⟩ := cylinder_formula hw' hb sub hx φ he hA
  obtain ⟨v,hv,r,er⟩ := cylinder_formula hw' hb sub hx φ he (compl_mem_reals hb hA)
  obtain ⟨P,hP,Q,hQ,lp,rq,i⟩ :=
    m.compare_formula hm hc hg w hw hf u hu v hv l r X hX C hC px pc
      ((el _ hX).mp cx) ((er _ hC).mp cc)
  exact i (hj.opposite hw' hP hQ ((el _ hP).mpr lp) ((er _ hQ).mpr rq))

theorem stable_sign (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ J, EndpointIdeal W J → ∀ x ∈ B, ∀ φ : Formula 2,
    (∀ z ∈ W, z ∈ family J ↔ φ.sat W (args x z)) →
    ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
    ∀ A ∈ reals B, ∀ X ∈ reals W, Pseudo w X → Cylinder J A X →
    ∀ Y ∈ reals W, Pseudo w Y → Cylinder J A Y :=
  (stage_intermediate e h hg ha).stable_sign hm hc hg

end Collapse

end Idempotent_Ultrafilters.Universe
