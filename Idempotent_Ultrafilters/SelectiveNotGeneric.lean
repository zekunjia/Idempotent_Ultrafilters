module

public import Idempotent_Ultrafilters.NonMahlo
public import Idempotent_Ultrafilters.CollapseLeastExtension
public import Idempotent_Ultrafilters.RawOrdinals

/-! # A selective ultrafilter which is not generic over the least real model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

noncomputable section


open RelativeL

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem constructible_ground (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (l : build M ∅ = M) : build ((site h e.height).ext G) ∅ = M := by
  have same := (models e h hc hg).ordinal_height
  apply Set.Subset.antisymm (minimal h h.empty (fun a ma oa => (same a oa).mp ma))
  intro x hx
  obtain ⟨a,ha,oa,m⟩ := (show x ∈ build M ∅ by rwa [l])
  exact ⟨a,(same a oa).mpr ha,oa,m⟩

/-- On a non-Mahlo collapse a single selective family witnesses both
failures: genericity and generation of every ultrafilter by its limits. -/
theorem selective_not_generic (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (l : build M ∅ = M) (bad : ¬ Tower.Mahlo M K) :
    let W := (site h e.height).ext G
    ∃ p, family p ∈ W ∧ SelectiveOn W p ∧
      (¬ ∃ F : Set (Reservoir (overReals W)), Generic F ∧ genericFamily F = p) ∧
      let N := overFamily W p
      OrdersReals N ∧ InternalChoice N ∧
      ∃ q, Rel.IsUF N q ∧ Mixed.FreeOn (reals N) q ∧ Mixed.IdempotentOn (reals N) q ∧
        ¬ Rel.Generated N p q := by
  intro W
  have m := models e h hc hg
  have hw := m.outer
  have nm : ¬ Tower.Mahlo (build W ∅) K := by
    rw [constructible_ground e h hc hg l]
    exact bad
  obtain ⟨p,mp,sp,w⟩ := Tower.selective_of_not_mahlo hw
    (m.choice.dependentChoice hw) m.first (continuum e h hc hg) nm
  have f := least_family hw mp
  have order := w _ f.toRealModel f.added
  have q := f.nongenerated hw sp order
  refine ⟨p,mp,sp,?_,order,f.choice order,q⟩

  rintro ⟨F,hF,rfl⟩
  have n := least_reals hw
  obtain ⟨_,adj,_,_,_,no,_⟩ := least_extension e h hm hc hg n hF
  have re := n.same.symm.trans adj.same
  have mr : family (reals W) ∈ (reservoirSite n.zf).ext F := by
    rw [re]
    exact reals_mem adj.zf
  have inc : overFamily W (genericFamily F) ⊆ (reservoirSite n.zf).ext F :=
    minimal adj.zf (insert_mem adj.zf adj.added mr)
      (fun a ma oa => adj.includes ((n.ord a oa).mpr ma))
  obtain ⟨u,hu,free,idm,_⟩ := q
  have same := f.same.trans re
  exact no ⟨u,inc hu.internal,same ▸ free,same ▸ idm⟩

end

end Idempotent_Ultrafilters.Universe.Collapse
