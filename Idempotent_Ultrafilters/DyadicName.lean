module

public import Idempotent_Ultrafilters.DyadicBoard
public import Idempotent_Ultrafilters.MassAtlasCode
public import Idempotent_Ultrafilters.SampleDecide

/-! # A digit-sequence name and its uniform decision predicate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Mass

variable {M W : Set V} {d : Space M} {N : SampleNames d.site}

/-- A single row suffices for the digit sequence. The first component
of the response name is not used. -/
theorem name {t : ℕ → V} (mt : omegaGraph t ∈ M) (ev : ∀ i, d.Event (t i)) :
    ∃ N : SampleNames d.site, N.labels = {∅} ∧
      ∀ H i, d.Hit H (t i) ↔ i ∈ N.row H ∅ := by
  have h := d.model
  have ml : ({∅} : V) ∈ M := insert_mem h h.empty h.empty
  obtain ⟨U,mu,eu⟩ := cross_mem h ml h.infinity
  let f (x : V) := t (num (rightPart x))
  have mf : Endomap M f := fun a => Diagonal.term h mt ((a.rightPart h).num h)
  obtain ⟨T,mT,e⟩ := d.event_table mu mf
  refine ⟨⟨_,∅,T,ml,h.empty,mT⟩,rfl,fun H i => ?_⟩
  have a := e H _ ((eu _).mpr ⟨∅,ZFSet.mem_singleton.mpr rfl,_,nat_mem_omega i,rfl⟩)
  simp only [f,rightPart_pair,num_nat] at a
  exact (a (ev i)).symm

theorem weighted_of_decision (hc : InternalChoice M) (hm : M.Countable)
    (hw : TransitiveZF W) (cw : InternalChoice W) (sub : M ⊆ W)
    (hs : SmallSet W d.site.carrier) (sp : SmallSet W (internalPower M d.site.carrier))
    {t : ℕ → V} {w : Weights} (law : Realized d t w) (labels : N.labels = {∅})
    (read : ∀ H i, d.Hit H (t i) ↔ i ∈ N.row H ∅) {A : Mixed.Family} {L : V} (ml : L ∈ M)
    (sign : ∀ H, d.site.GroundGeneric H → d.site.labels H ∈ W →
      ((∃ q ∈ H, d.site.code q ∈ L) ↔ N.row H ∅ ∈ A)) : Weighted W A w := by
  have ne : (∅ : V) ∈ N.labels := by simp [labels]
  have cover (x) (hx : x ∈ N.labels) : ∃ _ : ℕ, (∅ : V) = x :=
    ⟨0,(ZFSet.mem_singleton.mp (labels ▸ hx)).symm⟩
  obtain ⟨D,ix,mask,positive,_⟩ := Sample.Board.of_small d.model hw (cw.dependentChoice hw) sub
    d.site hs (fun _ => mem_internalPower) sp N ne ml (label := fun _ => ∅)
    (constant_mem hw hw.empty) (fun _ => ne) cover
  exact weighted_of_board hc hm hw cw sub ix law
    (fun H _ i => by rw [mask]; exact read H i)
    (fun H hg hH => by rw [positive,mask]; exact sign H hg hH)

theorem regular_of_decision (hc : InternalChoice M) (hm : M.Countable)
    (hw : TransitiveZF W) (cw : InternalChoice W) (sub : M ⊆ W)
    (hs : SmallSet W d.site.carrier) (sp : SmallSet W (internalPower M d.site.carrier))
    {t : ℕ → V} (fair : d.Fair t) (labels : N.labels = {∅})
    (read : ∀ H i, d.Hit H (t i) ↔ i ∈ N.row H ∅) {A : Mixed.Family} {L : V} (ml : L ∈ M)
    (sign : ∀ H, d.site.GroundGeneric H → d.site.labels H ∈ W →
      ((∃ q ∈ H, d.site.code q ∈ L) ↔ N.row H ∅ ∈ A)) : Regular W A :=
  (weighted_uniform W A).mp (weighted_of_decision hc hm hw cw sub hs sp fair labels read ml sign)

theorem response (labels : N.labels = {∅}) :
    ∃ u ∈ M, ∀ H, d.site.GroundGeneric H → ∃ a : V,
      d.site.value H u = ZFSet.pair a (real (N.row H ∅)) := by
  have ne : (∅ : V) ∈ N.labels := by simp [labels]
  obtain ⟨u,mu,value⟩ := N.response_name d.model ne
  refine ⟨_,mu,fun H hg => ?_⟩
  obtain ⟨F,s,r,_⟩ := N.reading H (fun _ => ∅) (fun _ => ne)
    (fun _ m => ⟨0,(ZFSet.mem_singleton.mp (labels ▸ m)).symm⟩)
  exact ⟨_,value H hg F s r⟩

end Idempotent_Ultrafilters.Universe.Dyadic
