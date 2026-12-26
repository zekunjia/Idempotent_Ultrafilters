module

public import Idempotent_Ultrafilters.UniformTable
public import Idempotent_Ultrafilters.UniformStack
public import Idempotent_Ultrafilters.CollapseCones

/-! # Local uniformization below the ordinal-real inner model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

/-- Only the initial definition is obtained from the larger model.
The uniformizing graph is constructed in the target model itself. -/
theorem uniform_of_sub (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (n : RealModel ((site h e.height).ext G) N) (ndc : DependentChoice N)
    (nr : N ⊆ realInner ((site h e.height).ext G)) : UniformDomain N := by
  let W := (site h e.height).ext G
  have mo := models e h hc hg
  have hn := n.zf
  intro A ha hi R hr ht
  obtain ⟨T,hT,et⟩ := stack_mem hn hr
  have hd := (top W (seedParams W) 0).mem (hull_expr (inner_hull (nr hT)))
  obtain ⟨x,hx,φ,he⟩ := pack_named mo.outer seedParams.empty seedParams.pair hd
  obtain ⟨a,h₁,hxa⟩ := parameter_stage e h hc hg hx
  obtain ⟨b,h₂,hAb⟩ := real_stage e h hc hg (A := A) (n.sub ha)
  obtain ⟨c,h₃,ac,bc⟩ := common_bound e h₁ h₂
  obtain ⟨H,hh,hy,yi,ya⟩ := mathias_real e h hc hg h₃
    (X := A) (stage_up e h hg h₂ h₃ bc hAb) hi
  have hX : Mathias.path H ∈ reals N := n.same.symm ▸ hy
  obtain ⟨Y,hY,stack⟩ := stack_total hn ndc ha hr ht hX ya yi
  have test (P Q : Set ℕ) (hP : P ∈ reals N) (hQ : Q ∈ reals N) :
      Stack R P Q ↔ φ.sat W (args x (ZFSet.pair (real P) (real Q))) :=
    (et P hP Q hQ).symm.trans (he _ (n.sub (ordered_mem hn hP hQ)))
  obtain ⟨s,hs,_,C,hC,cs,ci,lt,k,hk,fk,hout⟩ :=
    local_table e h hm hc hg n h₃ (stage_up e h hg h₁ h₃ ac hxa) φ hh hy
      (Y := Y) (n.sub hY) ((test _ _ hX hY).mp stack)
  refine ⟨C,hC,cs.trans ya,ci,unstack hn hs hC lt hk fk ?_⟩
  intro E hE ec ei
  obtain ⟨Z,hZ,hkZ,hb⟩ := hout E hE ec ei
  exact ⟨Z,hZ,hkZ,(test _ _ (union_real hn (Two.finite_real hn hs) hE) hZ).mpr hb⟩

theorem uniform (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    UniformDomain (realInner ((site h e.height).ext G)) :=
  uniform_of_sub e h hm hc hg (RealModel.inner (models e h hc hg).outer)
    (models e h hc hg).dependent (Set.Subset.refl _)

end Collapse

end Idempotent_Ultrafilters.Universe
