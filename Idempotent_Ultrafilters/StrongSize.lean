module

public import Idempotent_Ultrafilters.StrongRegular

/-! # Small sets, power sets and products -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K X Y a b : V}

theorem BelowSize.of_cover (h : TransitiveZF M) (hy : BelowSize M K Y) {f : V}
    (hf : f ∈ M) (hu : Functional f) (he : ∀ x ∈ X, ∃ i ∈ Y, ZFSet.pair i x ∈ f) :
    BelowSize M K X := by
  obtain ⟨a,ha,g,hg,hv,ht⟩ := hy
  obtain ⟨B,hb,sub⟩ : ∃ B ∈ M, ∀ i j, ZFSet.pair i j ∈ g → i ∈ B := by
    refine ⟨_,h.unions _ (h.unions _ hg),?_⟩
    intro i j hij
    exact ZFSet.mem_sUnion.mpr ⟨{i}, ZFSet.mem_sUnion.mpr ⟨_,hij,
      ZFSet.mem_insert _ _⟩,ZFSet.mem_singleton.mpr rfl⟩
  have comp : Endomap M (fun u => applyGraph f (applyGraph g u)) :=
    fun t => (Term.param hf).app ((Term.param hg).app t h (fun _ _ => hv)) h (fun _ _ => hu)
  obtain ⟨r,hr,hr',p⟩ := comp.graph h hb
  refine ⟨a,ha,r,hr,hr',fun x hx => ?_⟩
  obtain ⟨i,hi,hix⟩ := he x hx
  obtain ⟨n,hn,en⟩ := ht i hi
  have hit := p n (sub _ _ en)
  rw [hv.apply_eq en,hu.apply_eq hix] at hit
  exact ⟨n,hn,hit⟩

theorem BelowSize.subset (h : BelowSize M K Y) (e : X ⊆ Y) : BelowSize M K X := by
  obtain ⟨a,ha,f,hf,hu,he⟩ := h
  exact ⟨a,ha,f,hf,hu,fun x hx => he x (e hx)⟩

theorem StrongLimit.power (e : StrongLimit M K) (h : TransitiveZF M)
    (sx : BelowSize M K X) (hy : Y ∈ M) (sub : ∀ y ∈ Y, y ⊆ X) :
    BelowSize M K Y := by
  obtain ⟨a,ha,f,hf,hu,cov⟩ := sx
  have am := h.transitive e.mem ha
  obtain ⟨B,hb,pow⟩ := h.power _ am
  have small := e.strong _ ha _ hb pow
  let R (t y : V) := ∀ i ∈ a, i ∈ t ↔ applyGraph f i ∈ y
  have d : Definable M fun v : Env 2 => R (v 0) (v 1) := by
    apply Tower.ball h (Term.param am)
    have i := first M 2
    have g := (Term.param hf).app i h (fun _ _ => hu)
    exact (i.mem (first M 1).weaken).iff (g.mem (first M 0).weaken.weaken)
  obtain ⟨g,hg,eg⟩ := relation_set h hb hy (R := R) d
  have spec (t y) (ht : ZFSet.pair t y ∈ g) : y ∈ Y ∧ R t y := by
    obtain ⟨u,_,z,hz,r,p⟩ := (eg _).mp ht
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp p
    exact ⟨hz,r⟩
  have mono (t y z) (ht : ZFSet.pair t y ∈ g) (hz : ZFSet.pair t z ∈ g) : y ⊆ z := by
    intro x hx
    obtain ⟨i,hi,p⟩ := cov x (sub _ (spec _ _ ht).1 hx)
    have eq := ((spec _ _ ht).2 i hi).symm.trans ((spec _ _ hz).2 i hi)
    rw [hu.apply_eq p] at eq
    exact eq.mp hx
  apply small.of_cover h hg (fun t y z r s => ZFSet.ext fun _ => ⟨fun a => mono t y z r s a,fun a => mono t z y s r a⟩)
  intro y hY
  obtain ⟨t,ht,et⟩ :=
    (((Term.param hf).app (first M 0) h (fun _ _ => hu)).mem
      (Term.param (h.transitive hy hY))).separate h am
  have tb := (pow _).mpr ⟨ht,fun i hi => ((et i).mp hi).1⟩
  exact ⟨_,tb,(eg _).mpr ⟨_,tb,_,hY,fun i hi => (et i).trans (and_iff_right hi),rfl⟩⟩

theorem StrongLimit.product (e : StrongLimit M K) (h : TransitiveZF M)
    (ha : a ∈ K) (hb : b ∈ K) :
    ∃ Y ∈ M, BelowSize M K Y ∧ ∀ i ∈ a, ∀ j ∈ b, ZFSet.pair i j ∈ Y := by
  obtain ⟨c,hc,ac,bc⟩ : ∃ c ∈ K, a ⊆ c ∧ b ⊆ c := by
    rcases (e.ordinal.mem ha).mem_trichotomous (e.ordinal.mem hb) with lt|rfl|gt
    · exact ⟨b,hb,(e.ordinal.mem hb).subset_of_mem lt,fun _ x => x⟩
    · exact ⟨_,ha,fun _ x => x,fun _ x => x⟩
    · exact ⟨a,ha,fun _ x => x,(e.ordinal.mem ha).subset_of_mem gt⟩
  have hm := h.transitive e.mem hc
  obtain ⟨P,hp,pe⟩ := h.power _ hm
  obtain ⟨Q,hq,qe⟩ := h.power _ hp
  refine ⟨Q,hq,e.power h (e.strong c hc P hp pe) hq (fun _ x => ((qe _).mp x).2),?_⟩
  intro i hi j hj
  have mi := h.transitive hm (ac hi)
  have mj := h.transitive hm (bc hj)
  apply (qe _).mpr
  refine ⟨ordered_mem h mi mj,?_⟩
  intro t ht
  apply (pe _).mpr
  refine ⟨h.transitive (ordered_mem h mi mj) ht,?_⟩
  rcases ZFSet.mem_pair.mp ht with rfl|rfl
  · intro x hx
    rw [ZFSet.mem_singleton.mp hx]; exact ac hi
  · intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl|rfl
    · exact ac hi
    · exact bc hj

end Idempotent_Ultrafilters.Universe
