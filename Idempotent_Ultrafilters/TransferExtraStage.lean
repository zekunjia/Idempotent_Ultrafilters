module

public import Idempotent_Ultrafilters.TransferExtraSubset
public import Idempotent_Ultrafilters.CompareIntermediateTrace
public import Idempotent_Ultrafilters.CollapseMassPower
public import Idempotent_Ultrafilters.StrongDescentOrder

/-! # Bounded ordinal parameters and preservation of inaccessibility -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL

variable {M D N : Set V} {K a b : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}

theorem Intermediate.strongLimit (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (cn : InternalChoice N) : StrongLimit N K := by
  let W := (site h e.height).ext G
  have zf : TransitiveZF W := (site h e.height).generic_extension h hg
  have mk := m.base e.height
  have bounds (A) (small : SmallSet W A) (f) (mf : f ∈ N) (fn : Functional f) :
      ∃ c ∈ K, ∀ i ∈ A, ∀ j ∈ K, ZFSet.pair i j ∈ f → j ∈ c := by
    let X := ZFSet.sep (fun j => ∃ i ∈ A, ZFSet.pair i j ∈ f) K
    have sx : X ⊆ K := fun _ ex => (ZFSet.mem_sep.mp ex).1
    have t : SmallSet W X := small.of_cover zf (m.sub hg mf) fn
      (fun _ ex => (ZFSet.mem_sep.mp ex).2)
    obtain ⟨c,hc,sc⟩ := bounded e h hc hg sx t
    exact ⟨c,hc,fun _ hi _ hj x => sc (ZFSet.mem_sep.mpr ⟨hj,_,hi,x⟩)⟩
  refine ⟨mk,e.ordinal,(e.ordinals _).mpr ⟨e.core.infinity,omega_ordinal⟩,
    fun a ha => bounds a (core_small e h hc hg ((e.ordinals _).mp ha).1),?_⟩
  intro a ha X mx pow
  obtain ⟨L,ml,o⟩ := cn.wellOrder m.zf mx
  apply o.small_of_bounded m.zf mx ml mk e.ordinal
  apply bounds X
  exact (small_power e h hc hg m ((e.ordinals _).mp ha).1).subset
    (fun _ hx => mem_internalPower.mpr ((pow _).mp hx))

theorem bounded_intermediate (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) (mb : b ∈ (site h e.height).ext G) (sb : b ⊆ a) :
    let W := (site h e.height).ext G
    let B := overSubset W a b
    Intermediate e h G B ∧ InternalChoice B ∧ StrongLimit B K := by
  intro W B
  let S := site h e.height
  have hw := S.generic_extension h hg
  have ma := h.transitive e.height ha
  obtain ⟨t,ht,bt⟩ := subset_stage e h hc hg ((e.ordinals _).mp ha).1 mb sb
  let T := site h (h.transitive e.height ht)
  have tf := trace_generic h e.height (h.transitive e.height ht) (e.ordinal.subset_of_mem ht) hg
  obtain ⟨Q,i,U,F,small,hf,eq⟩ := overSubset_presentation T h hl tf hw
    (S.ordinals h hg.1) ma (e.ordinal.mem ha) mb bt sb
  change U.ext F = B at eq
  have m : Intermediate e h G M := by
    refine ⟨h,Set.Subset.refl _,fun c cK => ⟨c,cK,fun _ x => x,_,_,
      site h (h.transitive e.height cK),trace c G,⟨_,e.carrier h cK,fun _ x => x⟩,
      trace_generic h e.height (h.transitive e.height cK) (e.ordinal.subset_of_mem cK) hg,rfl⟩⟩
  obtain ⟨D',md,pow⟩ := e.power h (e.carrier h ht)
  have cov : U.carrier ⊆ D' := fun _ x => (pow _).mpr (mem_internalPower.mp (small x))
  have sub : B ⊆ W := build_sub hw (insert_mem hw mb (S.includes h hg.1 ma))
  have lf : U.labels F ∈ W := sub (eq ▸ U.generic_mem h hf.1)
  have n : Intermediate e h G B := eq ▸ m.extend hc hg U md cov hf lf
  have cn : InternalChoice B := eq ▸ U.full_choice h hf.1 (U.generic_extension h hf) hc
  exact ⟨n,cn,n.strongLimit hc hg cn⟩

end Idempotent_Ultrafilters.Universe.Collapse
