module

public import Idempotent_Ultrafilters.MathiasTransfer
public import Idempotent_Ultrafilters.MathiasSweep
public import Idempotent_Ultrafilters.MathiasTruth

/-! # Ramsey regularity for ordinal-real definable families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem homogeneous (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) {x : V} (hx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (φ : Formula 2) (p : Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G))) :
    let W := (site h e.height).ext G
    ∃ B ∈ reals W, B ⊆ p.A ∧ B.Infinite ∧ ∀ E ∈ reals W, E ⊆ B → E.Infinite →
      (φ.sat W (args x (real (p.s ∪ E))) ↔ φ.sat W (args x (real (p.s ∪ B)))) := by
  intro W
  let S := site h (h.transitive e.height ha)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have hn := stage_zf e h hg ha
  have dc := (S.full_choice h ag.1 hn hc).dependentChoice hn
  have hk := S.includes h ag.1 e.height
  obtain ⟨ψ,spec⟩ := possible_formula φ
  obtain ⟨q,qp,qs,dec⟩ := Mathias.decide hn dc hk hx ψ p
  obtain ⟨H,hH,hq,_,hs⟩ := mathias_over_stage e h hc hg ha q
  let C := Mathias.path H
  have cr : C ∈ reals W := hs (Mathias.path_real hn hH)
  have ci : C.Infinite := Mathias.path_infinite hn hH
  have bs := Mathias.path_bounds hH.1 hq
  rw [qs] at bs
  have ww := (site h e.height).generic_extension h hg
  have sp := Two.finite_real ww p.fin
  let B := C \ p.s
  have bq : B ⊆ q.A := fun _ hj => (bs.2 hj.1).resolve_left hj.2
  have cb : p.s ∪ B = C := Set.union_sdiff_cancel bs.1
  refine ⟨B,diff_real ww cr sp,bq.trans qp.2.2,ci.sdiff p.fin,?_⟩
  intro E he eb ei
  let Y := p.s ∪ E
  have ys : Y ⊆ C := Set.union_subset bs.1 (eb.trans Set.sdiff_subset)
  have yi : Y.Infinite := ei.mono Set.subset_union_right
  obtain ⟨J,hJ,ej⟩ := Mathias.hereditary hn dc (Mathias.strong_sweep hn dc) hH ys yi
  have jq : q ∈ J := by
    rw [Mathias.mem_iff hn hJ,ej,qs]
    exact ⟨Set.subset_union_left,Set.union_subset_union_right _ (eb.trans bq)⟩
  let T := Mathias.site hn
  have tr : ∀ L, T.GroundGeneric L → Mathias.path L ∈ reals W →
      (ψ.sat (T.ext L) (Fin.cons (real (Mathias.path L)) (args K x)) ↔
        φ.sat W (args x (real (Mathias.path L)))) := by
    intro L hl lr
    have lt := T.generic_extension hn hl
    have sx := T.includes hn hl.1 hx
    have sy := Mathias.path_real hn hl
    exact (spec _ lt K (T.includes hn hl.1 hk) x sx _ sy).trans
      (mathias_transfer e h hm hc hg ha hl lr φ x sx _ sy)
  have jr : Mathias.path J ∈ reals W := ej.symm ▸ union_real ww sp he
  have eq := (tr J hJ jr).symm.trans ((dec J H hJ hH jq hq).trans (tr H hH cr))
  rw [ej] at eq
  rw [cb]
  exact eq

end Collapse

end Idempotent_Ultrafilters.Universe
