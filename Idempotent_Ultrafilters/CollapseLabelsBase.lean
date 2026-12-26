module

public import Idempotent_Ultrafilters.CollapseStages
public import Idempotent_Ultrafilters.MathiasCollapse

/-!
# Capturing arbitrary subsets of a small ground set at a bounded stage

The ordinal indexing a small ground set is itself in the inaccessible
cut. Thus a bounded initial collapse already gives a countable cover.
Subsets in the full extension are coded by reals relative to this cover.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K A B : V} {G : Set (P K)}

theorem small_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (hA : A ∈ D) :
    ∃ a : V, ∃ ha : a ∈ K, SmallSet ((site h (h.transitive e.height ha)).ext (trace a G)) A := by
  obtain ⟨L,hl,ho⟩ := (e.core_choice h hc).wellOrder e.core hA
  obtain ⟨o,hm,hord,f,hf,hu,cover⟩ := ho.ordinal_cover e.core hA hl
  have ha : insert o o ∈ K :=
    (e.ordinals _).mpr ⟨insert_mem e.core hm hm,ZFSet.isOrdinal_succ hord⟩
  have ma := h.transitive e.height ha
  have ag := trace_generic h e.height ma (e.ordinal.subset_of_mem ha) hg
  have small := collapses h ma ag (ZFSet.mem_insert o o)
  exact ⟨_,ha,small.of_cover (stage_zf e h hg ha)
    ((site h ma).includes h ag.1 (e.part hf)) hu cover⟩

theorem subset_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (hA : A ∈ D) (hB : B ∈ (site h e.height).ext G) (sub : B ⊆ A) :
    ∃ b : V, ∃ hb : b ∈ K, B ∈ (site h (h.transitive e.height hb)).ext (trace b G) := by
  obtain ⟨a,ha,f,hf,hu,cover⟩ := small_stage e h hc hg hA
  let W := (site h e.height).ext G
  have hw := (site h e.height).generic_extension h hg
  have fw : f ∈ W := trace_subset h e.height (h.transitive e.height ha) hg hf
  let R := {n : ℕ | ∃ z ∈ B, ZFSet.pair (nat n) z ∈ f}
  have code : Definable W (fun v : Env 1 => num (v 0) ∈ R) := by
    change Definable W (fun v : Env 1 => ∃ z ∈ B, ZFSet.pair (nat (num (v 0))) z ∈ f)
    apply Tower.bex hw (Term.param hB)
    exact (Term.param fw).relation ((first W 0).num hw).lift (first W 1) hw
  have hr : R ∈ reals W :=
    (realAbstraction hw (fun _ : Env 0 => fun n => n ∈ R) code).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨c,hc',hrc⟩ := real_stage e h hc hg hr
  obtain ⟨b,hb,ab,cb⟩ := common_bound e ha hc'
  let N := (site h (h.transitive e.height hb)).ext (trace b G)
  have hn := stage_zf e h hg hb
  have bg := trace_generic h e.height (h.transitive e.height hb) (e.ordinal.subset_of_mem hb) hg
  have an : A ∈ N := (site h (h.transitive e.height hb)).includes h bg.1 (e.part hA)
  have fn : f ∈ N := stage_up e h hg ha hb ab hf
  have rn : real R ∈ N := stage_up e h hg hc' hb cb hrc
  have decodeTest : Definable N (fun v : Env 1 => ∃ i ∈ real R, ZFSet.pair i (v 0) ∈ f) := by
    apply Tower.bex hn (Term.param rn)
    exact (Term.param fn).relation (first N 1) (first N 0).weaken hn
  obtain ⟨Y,hy,ey⟩ := decodeTest.separate hn an
  have eq : Y = B := by
    apply ZFSet.ext
    intro z
    rw [ey]
    constructor
    · rintro ⟨_,i,hi,hiz⟩
      obtain ⟨n,⟨y,hy',hny⟩,rfl⟩ := mem_real_iff.mp hi
      exact (show y = z from hu hny hiz) ▸ hy'
    · intro hz
      obtain ⟨n,hnz⟩ := cover z (sub hz)
      exact ⟨sub hz,_,mem_real.mpr (show n ∈ R from ⟨z,hz,hnz⟩),hnz⟩
  exact ⟨b,hb,eq ▸ hy⟩

end Idempotent_Ultrafilters.Universe.Collapse
