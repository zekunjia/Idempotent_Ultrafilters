module

public import Idempotent_Ultrafilters.FefermanPackGround

/-! # Cofinality of invariant stages under finite-row rearrangements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open scoped Classical

variable {M : Set V} {G : Set (P rows)} {K : V} {h : TransitiveZF M}
  {π : ℕ × ℕ → ℕ × ℕ} {b : ℕ}

namespace Chart

theorem all (b : ℕ) : Large b rows :=
  ⟨fun _ e => e,fun i _ => ZFSet.mem_range.mpr ⟨i,rfl⟩⟩

theorem cover (b : ℕ) {a : V} (f : FiniteV a) (s : a ⊆ rows) :
    ∃ d : V, FiniteV d ∧ Large b d ∧ a ⊆ d := by
  let A := fun i : Fin b => alphabet i.val
  have fin : FiniteV (ZFSet.range A) :=
    (Set.finite_range A).subset (fun _ m => ZFSet.mem_range.mp m)
  refine ⟨a ∪ ZFSet.range A,f.union fin,⟨?_,fun i hi =>
    ZFSet.mem_union.mpr (.inr (ZFSet.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩))⟩,left_le _ _⟩
  intro z hz
  rcases ZFSet.mem_union.mp hz with t|t
  · exact s t
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp t
  exact ZFSet.mem_range.mpr ⟨i.val,rfl⟩

theorem seed_iff (hg : (cohen h).GroundGeneric G) (b : ℕ) (x : V) :
    x ∈ seed h G ↔ x ⊆ ZFSet.omega ∧
      ∃ d, ∃ f : FiniteV d, ∃ l : Large b d, x ∈ stage h G f l.1 := by
  rw [mem_seed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,fa,sa,m⟩
    obtain ⟨d,fd,ld,t⟩ := cover b fa sa
    have a' := trace_subset h (stage_mem h fd ld.1) (stage_mem h fa sa)
      (stage_generic h hg fd ld.1)
    rw [trace_trace t] at a'
    exact ⟨d,fd,ld,a' m⟩
  · rintro ⟨d,f,l,m⟩
    exact ⟨d,f,l.1,m⟩

end Chart

theorem chart_view (hπ : Function.Involutive π) (int : Chart M π)
    (b : ℕ) (fix : ∀ i j, b ≤ i → π (i,j) = (i,j)) (hg : (cohen h).GroundGeneric G) :
    ∃ J, View h G J ∧ ∀ i j u, (∃ p ∈ J, bit i j u ∈ (Collapse.decode rows p).val) ↔
      ∃ p ∈ G, bit (π (i,j)).1 (π (i,j)).2 u ∈ (Collapse.decode rows p).val := by
  let a := Chart.all b
  let S := cohen h
  have gm : S.GroundMap (Chart.change hπ fix a) := Chart.ground hπ fix a h (rows_mem h) int
  have jj := S.transport_generic h gm hg
  refine ⟨_,⟨jj,S.transport_ext h gm hg,?_⟩,?_⟩
  · apply ZFSet.ext
    intro x
    rw [Chart.seed_iff jj b,Chart.seed_iff hg b]
    apply and_congr_right
    intro _
    apply exists_congr
    intro d
    apply exists_congr
    intro f
    apply exists_congr
    intro l
    have mg := stage_generic h hg f l.1
    let T := site h (stage_mem h f l.1)
    rw [stage,stage,Chart.restrict hπ fix a l,
      T.transport_ext h (Chart.ground hπ fix l h (stage_mem h f l.1) int) mg]
  intro i j u
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,m⟩
    rw [Chart.read,Chart.image] at m
    obtain ⟨z,hz,e⟩ := m
    have t := congrArg (Chart.move π) e
    rw [Chart.twice hπ a ((Collapse.decode rows p).row _ hz),Chart.move_bit] at t
    exact ⟨p,hp,t ▸ hz⟩
  · rintro ⟨p,hp,m⟩
    refine ⟨_,Set.mem_image_of_mem _ hp,?_⟩
    rw [Chart.read,Chart.image]
    exact ⟨_,m,by rw [Chart.move_bit,Prod.mk.eta,hπ]⟩

end Idempotent_Ultrafilters.Universe.Feferman
