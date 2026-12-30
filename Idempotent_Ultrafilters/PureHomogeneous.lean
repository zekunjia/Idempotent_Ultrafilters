module

public import Idempotent_Ultrafilters.PureHomogeneousBase
public import Idempotent_Ultrafilters.PureDecision
public import Idempotent_Ultrafilters.RawFullChoice
public import Idempotent_Ultrafilters.InnerSmallBase

/-!
# Homogeneous sets belonging to a prescribed selective ultrafilter

Use pure decision over the earlier stage and a large pseudointersection
in the full collapse. Every infinite subset of the resulting large set
is generic for the restricted Mathias forcing. Truth transfers from each
such intermediate extension to the same full collapse.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)} {U u : Mixed.Family}

theorem pure_homogeneous (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) {x : V} (hx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (φ : Formula 2) (hU : SelectiveOn ((site h e.height).ext G) U)
    (hu : family u ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (su : SelectiveOn ((site h (h.transitive e.height ha)).ext (trace a G)) u)
    (sub : u ⊆ U) :
    let W := (site h e.height).ext G
    ∃ B ∈ U, ∀ E ∈ reals W, E ⊆ B → E.Infinite →
      (φ.sat W (args x (real E)) ↔ φ.sat W (args x (real B))) := by
  intro W
  let S := site h (h.transitive e.height ha)
  let N := S.ext (trace a G)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have hn := stage_zf e h hg ha
  have cn := S.full_choice h ag.1 hn hc
  have hk := S.includes h ag.1 e.height
  have nw := trace_subset h e.height (h.transitive e.height ha) hg
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨ψ,spec⟩ := possible_formula φ
  obtain ⟨A,ha',dec⟩ := Pure.decide_through hn cn hu su hk hx ψ
  have sm := (stage_countable e h hc hg ha).subset (family_sub.mpr su.1.subset)
  obtain ⟨C,hC,ps⟩ := Pure.selective_pseudo hw hU (nw hu) sm sub
  let B := C ∩ A
  have hb : B ∈ U := hU.1.inter hC (sub ha')
  have bi := Pure.large_infinite hw hU.1 hb
  let T := Pure.site hn hu
  have gen (E : Set ℕ) (eb : E ⊆ B) (ei : E.Infinite) :
      T.GroundGeneric (Pure.through N u E) :=
    Pure.generic hn cn hu su ⟨ei,fun D hd => (ps.2 D hd).subset
      (Set.sdiff_subset_sdiff_left (eb.trans Set.inter_subset_left))⟩
  obtain ⟨d,md,ed⟩ := Pure.path_name hn hu su.1
  have tr (E : Set ℕ) (me : E ∈ reals W) (ei : E.Infinite)
      (ge : T.GroundGeneric (Pure.through N u E)) :
      ψ.sat (T.ext (Pure.through N u E)) (Fin.cons (real E) (args K x)) ↔
        φ.sat W (args x (real E)) := by
    have m := pure_intermediate e h hc hg ha hu me ge
    have inc := T.includes hn ge.1
    have sy := (T.mem_ext (Pure.through N u E) _).mpr ⟨d,md,ed E ei⟩
    exact (spec _ m.zf K (inc hk) x (inc hx) _ sy).trans
      (m.transfer hm hc hg φ (inc hx) sy)
  refine ⟨B,hb,?_⟩
  intro E me eb ei
  have ge := gen E eb ei
  have gb := gen B Set.Subset.rfl bi
  exact (tr E me ei ge).symm.trans
    ((dec E B ei bi (eb.trans Set.inter_subset_right) Set.inter_subset_right ge gb).trans
      (tr B (hU.1.subset hb) bi gb))

end Idempotent_Ultrafilters.Universe.Collapse
