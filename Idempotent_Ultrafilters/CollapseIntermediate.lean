module

public import Idempotent_Ultrafilters.CollapseLabelsBase
public import Idempotent_Ultrafilters.CollapseAbsorb

/-! # Intermediate models with cofinally many small forcing presentations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

/-- A small extension in the collapse need not itself be an initial
segment. It suffices that arbitrarily late segments can be recovered
from it by forcing on subsets of ground sets below the cut. -/
structure Intermediate (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (G : Set (P K)) (N : Set V) : Prop where
  zf : TransitiveZF N
  base : M ⊆ N
  cofinal : ∀ c ∈ K, ∃ b, ∃ hb : b ∈ K, c ⊆ b ∧
    ∃ I : Type, ∃ _ : Preorder I, ∃ T : Site N I, ∃ F,
      (∃ A ∈ D, T.carrier ⊆ A) ∧ T.GroundGeneric F ∧
      T.ext F = (site h (h.transitive e.height hb)).ext (trace b G)

variable {e : InaccessibleCut M D K} {h : TransitiveZF M}

theorem stage_intermediate (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) :
    Intermediate e h G ((site h (h.transitive e.height ha)).ext (trace a G)) := by
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  refine ⟨stage_zf e h hg ha,(site h (h.transitive e.height ha)).includes h ag.1,?_⟩
  intro c hc
  obtain ⟨b,hb,ab,cb⟩ := common_bound e ha hc
  obtain ⟨d,hd,small,hf,eq⟩ := interval_rows e h hg ha hb ab
  exact ⟨b,hb,cb,_,_,_,_,⟨_,e.carrier h hb,small⟩,hf,eq⟩

theorem Intermediate.below (m : Intermediate e h G N) :
    ∃ b, ∃ hb : b ∈ K, N ⊆ (site h (h.transitive e.height hb)).ext (trace b G) := by
  have ho := (e.ordinals _).mpr ⟨e.core.empty,ZFSet.isOrdinal_empty⟩
  obtain ⟨b,hb,_,I,i,T,F,_,hf,eq⟩ := m.cofinal _ ho
  exact ⟨b,hb,eq ▸ T.includes m.zf hf.1⟩

theorem Intermediate.sub (m : Intermediate e h G N)
    (hg : (site h e.height).GroundGeneric G) : N ⊆ (site h e.height).ext G := by
  obtain ⟨_,hb,s⟩ := m.below
  exact s.trans (trace_subset h e.height (h.transitive e.height hb) hg)

/-- Small forcing over such an intermediate model, when its labels
already occur in the ambient extension, gives another intermediate
model. Quotient forcing recovers every sufficiently late stage. -/
theorem Intermediate.extend (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {I : Type} [Preorder I]
    (S : Site N I) {A : V} (ha : A ∈ D) (sub : S.carrier ⊆ A)
    {H : Set I} (hh : S.GroundGeneric H) (hy : S.labels H ∈ (site h e.height).ext G) :
    Intermediate e h G (S.ext H) := by
  refine ⟨S.generic_extension m.zf hh,m.base.trans (S.includes m.zf hh.1),?_⟩
  have sl : S.labels H ⊆ A := fun _ hz => sub (S.labels_sub H hz)
  obtain ⟨d,hd,ld⟩ := subset_stage e h hc hg ha hy sl
  intro c hC
  obtain ⟨a,ha',ca,da⟩ := common_bound e hC hd
  obtain ⟨b,hb,ab,J,i,T,F,⟨B,mb,sm⟩,hf,eq⟩ := m.cofinal a ha'
  have labels := stage_up e h hg hd hb (fun _ hx => ab (da hx)) ld
  rw [← eq] at labels
  obtain ⟨C,U,cu,_,_,hu,eu⟩ := T.factor S m.zf hf hh labels
  exact ⟨b,hb,fun _ hx => ab (ca hx),_,_,U,_,⟨B,mb,fun _ x => sm (cu x)⟩,hu,eu.trans eq⟩

theorem Intermediate.tail (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) :
    ∃ b ∈ K, ∃ d, ∃ hd : d ∈ M, K = b ∪ d ∧ (∀ X ∈ b, X ∉ d) ∧
      ∃ J, (site m.zf (m.base hd)).GroundGeneric J ∧
        (site m.zf (m.base hd)).ext J = (site h e.height).ext G := by
  have ho := (e.ordinals _).mpr ⟨e.core.empty,ZFSet.isOrdinal_empty⟩
  obtain ⟨b,hb,_,I,i,U,F,hs,hf,ef⟩ := m.cofinal _ ho
  have h1 := stage_zf e h hg hb
  obtain ⟨d,hd,eu,ed,hw,ht,et⟩ := remaining_rows h e.height (h.transitive e.height hb)
    (e.ordinal.subset_of_mem hb) hg h1
  obtain ⟨J,hJ,eJ⟩ := absorb_small e h hc m.base m.zf hb hd eu U hs hf h1 ef hw ht
  exact ⟨b,hb,d,hd,eu,ed,J,hJ,eJ.trans et⟩

end Idempotent_Ultrafilters.Universe.Collapse
