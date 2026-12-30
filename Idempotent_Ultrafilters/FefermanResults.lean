module

public import Idempotent_Ultrafilters.FefermanDC
public import Idempotent_Ultrafilters.FefermanRows
public import Idempotent_Ultrafilters.FefermanStableLabels
public import Idempotent_Ultrafilters.FefermanLabelOrder
public import Idempotent_Ultrafilters.FefermanPackFresh
public import Idempotent_Ultrafilters.FragmentChoice

/-!
# The finite-stage real model and its reservoir extension

Start over a constructible ground with countably many Cohen reals.
Take the least model over the ground containing the set of all reals
in finite-row extensions. It satisfies dependent choice and has no free
ultrafilter. Its reservoir extension satisfies choice and has a free
idempotent outside the images of all finite sums of the generic.

For existence of a countable pair one may first pass to the constructible
part of any countable transitive model of ZF.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G : Set (P rows)} {h : TransitiveZF M}

theorem minimal (hg : (cohen h).GroundGeneric G) {N : Set V} (hn : TransitiveZF N)
    (lo : M ⊆ N) (inside : seed h G ∈ N) : model h G ⊆ N :=
  RelativeL.minimal hn inside fun a ma oa => lo (((cohen h).ordinals h hg.1 a oa).mp ma)

theorem over_reals (hg : (cohen h).GroundGeneric G) :
    RelativeL.overReals (model h G) = model h G := by
  have z := zf h hg
  refine Set.Subset.antisymm (RelativeL.build_sub z (reals_mem z)) ?_
  have tr := RelativeL.reals_transitive z
  have w := RelativeL.build_zf z (reals_mem z) tr
  apply RelativeL.minimal w _ fun a ma oa =>
    RelativeL.ordinals z tr
      (RelativeL.ordinals ((cohen h).generic_extension h hg) (seed_transitive h hg) ma oa) oa
  rw [← real_domain hg]
  exact RelativeL.seed_inside z _

theorem bands (hg : (cohen h).GroundGeneric G) (hl : RelativeL.build M ∅ = M) : Bands h G := by
  intro c hc
  obtain ⟨k,_,fresh⟩ := Pack.fresh_row hg hc
  exact ⟨_,_,agreement_mono G c k,stableLabels hg hc k,
    ordered_labels hg hl.symm (Fragment.constructible_choice h hl) hc k,fresh⟩

/-- Dependent choice is proved in the intermediate model, not transferred
from the larger model, whose real domain differs. -/
theorem dc (hg : (cohen h).GroundGeneric G) (hl : RelativeL.build M ∅ = M) :
    DependentChoice (model h G) :=
  dc_of_bands hg (bands hg hl)

/-- This model contains each individual row, but not their collection. -/
theorem intermediate (hg : (cohen h).GroundGeneric G) (hl : RelativeL.build M ∅ = M) :
    let N := model h G
    M ⊆ N ∧ N ⊆ (cohen h).ext G ∧ TransitiveZF N ∧ DependentChoice N ∧ ¬ HasFree N ∧
      family (reals N) = seed h G ∧ (∀ i, realAt i G ∈ reals N) ∧
      family (Set.range (fun i => realAt i G)) ∉ N :=
  ⟨lower h hg hl.symm,upper h hg,zf h hg,dc hg hl,no_free hg,real_domain hg,
    realAt_mem hg,no_collection hg⟩

/-- The last assertion rules out every internally coded map, hence also
every internally coded permutation. -/
structure Expansion (N E : Set V) (v : Mixed.Family) : Prop where
  adjoins : Adjoins N E v
  order : OrdersReals E
  choice : InternalChoice E
  sums : ∀ n > 0, let s := finiteSum (reals E) v n
    family s ∈ E ∧ Mixed.FreeOn (reals E) s ∧ ¬ Mixed.IdempotentOn (reals E) s
  outside : ∃ q, family q ∈ E ∧ Mixed.FreeOn (reals E) q ∧ Mixed.IdempotentOn (reals E) q ∧
    ∀ n f, MapCode E f → ¬ Projection E (finiteSum (reals E) v n) q f

theorem extension (hg : (cohen h).GroundGeneric G) (hl : RelativeL.build M ∅ = M)
    {H : Set (Reservoir (model h G))} (hv : Generic H) :
    Expansion (model h G) ((reservoirSite (zf h hg)).ext H) (genericFamily H) := by
  have lo := lower h hg hl.symm
  have hi := upper h hg
  have hc := Fragment.constructible_choice h hl
  have z := zf h hg
  have d := dc hg hl
  have ad := hv.adjoins z d
  have o := ((cohen h).intermediate_idempotent h hc (small h) hg z d lo hi hv).1
  have cv := (reservoirSite z).preserve_cover z (hv.ground z) (cover hg)
  have r := (cohen h).intermediate_sums h hc (small h) hg z d lo hi hv
  exact ⟨ad,o,cv.choice ad.zf (o.realChoice ad.zf),r.1,r.2⟩

/-- Both generics exist. Countability is used for obtaining the filters
and is not a hypothesis in the results about arbitrary generics above. -/
theorem countable_pair (w : TransitiveZF M) (hm : M.Countable) :
    ∃ N E : Set V, N.Countable ∧ E.Countable ∧ TransitiveZF N ∧ DependentChoice N ∧
      ¬ HasFree N ∧ ∃ v, Expansion N E v := by
  let L := RelativeL.build M ∅
  have h : TransitiveZF L := RelativeL.build_zf w w.empty
    (by intro _ e; simp at e)
  have hl : RelativeL.build L ∅ = L := Fragment.constructible_fixed w
  have count : L.Countable := hm.mono (RelativeL.build_sub w w.empty)
  let p := (Collapse.decode rows).symm (Collapse.start rows)
  obtain ⟨G,hg,_,smallW,_⟩ := (cohen h).generic_exists h count p
  have hn := smallW.mono (upper h hg)
  have z := zf h hg
  have d := dc hg hl
  let q : Reservoir (model h G) := ⟨Set.univ,univ_real z,Set.infinite_univ⟩
  obtain ⟨H,hv,_,smallE,_⟩ := adjoin z hn d q
  exact ⟨_,_,hn,smallE,z,d,no_free hg,_,extension hg hl hv⟩

end Idempotent_Ultrafilters.Universe.Feferman
