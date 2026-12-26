module

public import Idempotent_Ultrafilters.InnerDefinition
public import Idempotent_Ultrafilters.LayerIndex
public import Idempotent_Ultrafilters.UniformSat

/-! # Hereditarily definable sets from ordinals and reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- The hereditary class computed in the model, with ordinal and real arguments. -/
def realInner (M : Set V) := inner M (seedParams M)

open Hierarchy

theorem finite_seed (h : TransitiveZF M) {r : V} (hr : Bounded.Tag r) : r ∈ seedParams M := by
  induction hr with
  | number i => exact (seed_numbers h).small i
  | pair _ _ ih jh => exact Seed.ordered ih jh

theorem hull_witness (h : TransitiveZF M) {x : V} (hx : x ∈ hullOf M (seedParams M)) :
    ∃ r ∈ M ∩ seedParams M, ∃ a ∈ M ∩ seedParams M, ∃ L,
      Layer M L ∧ Points M r (ZFSet.sUnion L) a x := by
  obtain ⟨a,ha,φ,hφ⟩ := pack_named h seedParams.empty seedParams.pair hx.2
  obtain ⟨W,hw,hm,he,L,hl,rfl⟩ := reflect_formula h φ (h.pairing _ hx.1 _ ha.1)
  have tr {y z : V} (hy : y ∈ ZFSet.sUnion L) (hz : z ∈ y) : z ∈ ZFSet.sUnion L := by
    obtain ⟨t,ht,hyt⟩ := ZFSet.mem_sUnion.mp hy
    exact ZFSet.mem_sUnion.mpr ⟨y,hl.transitive h ht hyt,hz⟩
  have hx' := tr hm (ZFSet.mem_pair.mpr (Or.inl rfl))
  have ha' := tr hm (ZFSet.mem_pair.mpr (Or.inr rfl))
  obtain ⟨r,hr,hr'⟩ := localTruth_tag φ
  have eq (y : V) (hy : y ∈ ZFSet.sUnion L) :
      localTruth M r (ZFSet.sUnion L) y a ↔ y = x := by
    exact (hr' M h _ hw _ hy _ ha').trans
      ((he _ (Definable.cons_mem hy (fun _ => ha'))).trans (hφ _ (h.transitive hw hy)).symm)
  exact ⟨r,⟨hr.mem h,finite_seed h hr⟩,a,ha,L,hl,hx',(eq _ hx').mpr rfl,fun y hy => (eq y hy).mp⟩

def Presents (M : Set V) (p x : V) :=
  ∃ r ∈ M, r ∈ seedParams M ∧ ∃ a ∈ M, a ∈ seedParams M ∧ ∃ L ∈ M,
    Layer M L ∧ p = ZFSet.pair (layerIndex L) (ZFSet.pair r a) ∧
    Points M r (ZFSet.sUnion L) a x

theorem Presents.unique (h : TransitiveZF M) {p x y : V}
    (hx : Presents M p x) (hy : Presents M p y) : x = y := by
  obtain ⟨r,_,_,a,_,_,L,_,hl,rfl,e⟩ := hx
  obtain ⟨s,_,_,b,_,_,K,_,hk,eq,f⟩ := hy
  obtain ⟨hidx,hpair⟩ := ZFSet.pair_inj.mp eq
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hpair
  obtain rfl := hl.index_injective hk h hidx
  exact e.unique f

theorem presents_named (h : TransitiveZF M) {k : ℕ} {p x : Env k → V}
    (hp : Expr M (seedParams M) p) (hx : Expr M (seedParams M) x) :
    Named M (seedParams M) (fun v => Presents M (p v) (x v)) := by
  let inst : IncludesNumbers (seedParams M) := seed_numbers h
  unfold Presents
  apply Named.someValue
  have r := top M (seedParams M) k
  apply (seedParams.test h r).and
  apply Named.someValue
  have a := top M (seedParams M) (k+1)
  apply (seedParams.test h a).and
  apply Named.someValue
  have L := top M (seedParams M) (k+2)
  exact (layer_test L).and
    ((hp.weaken.weaken.weaken.eq
      ((layerIndex_named h L).pair (r.weaken.weaken.pair a.weaken h) h)).and
      (points_named h r.weaken.weaken (L.union h) a.weaken hx.weaken.weaken.weaken))

theorem presented (h : TransitiveZF M) {x : V} :
    x ∈ hullOf M (seedParams M) ↔ ∃ p ∈ M, p ∈ seedParams M ∧ Presents M p x := by
  constructor
  · intro hx
    obtain ⟨r,hr,a,ha,L,hl,e⟩ := hull_witness h hx
    refine ⟨_,ordered_mem h (layerIndex_mem h (hl.mem h)) (ordered_mem h hr.1 ha.1),?_,
      r,hr.1,hr.2,a,ha.1,ha.2,L,hl.mem h,hl,rfl,e⟩
    exact Seed.ordered (.ord (hl.index_ordinal h)) (.ordered hr.2 ha.2)
  · rintro ⟨_,_,_,r,hr,sr,a,ha,sa,L,_,hl,_,e⟩
    let inst : IncludesNumbers (seedParams M) := seed_numbers h
    have named := layer_named h (S := seedParams M) (fun _ _ => seedParams.ordinal) hl
    have hu := (hull_expr (n := 1) named).union h
    exact e.in_hull h (hull_intro ⟨hr,sr⟩)
      ⟨h.unions _ (hl.mem h),(top M (seedParams M) 0).eq hu⟩ (hull_intro ⟨ha,sa⟩)

theorem seed_visible (h : TransitiveZF M) : Visible M (seedParams M) := by
  have t := top M (seedParams M) 1
  have e := (seedParams.test h t).and (presents_named h t (top M (seedParams M) 0).weaken)
  apply e.ex.congr
  intro v _
  simp only [Fin.cons_zero,drop_cons]
  exact (presented h).symm

namespace realInner

theorem zf (h : TransitiveZF M) : TransitiveZF (realInner M) :=
  (seed_visible h).transitiveZF h
    (seedParams.mem_inner h ⟨h.infinity,(seed_numbers h).omega⟩)

theorem subset (M : Set V) : realInner M ⊆ M := inner_sub

theorem same_reals (h : TransitiveZF M) : reals (realInner M) = reals M :=
  Set.Subset.antisymm (fun _ e => subset M e)
    (fun _ e => seedParams.mem_inner h ⟨e,seedParams.real e⟩)

theorem same_ordinals (h : TransitiveZF M) {x : V} (ho : x.IsOrdinal) :
    x ∈ realInner M ↔ x ∈ M :=
  ⟨fun e => subset M e,fun e => seedParams.mem_inner h ⟨e,seedParams.ordinal ho⟩⟩

theorem test (h : TransitiveZF M) {k : ℕ} {a : Env k → V} (ha : Expr M (seedParams M) a) :
    Named M (seedParams M) (fun v => a v ∈ realInner M) :=
  (seed_visible h).test h ha

end realInner

end Idempotent_Ultrafilters.Universe
