module

public import Idempotent_Ultrafilters.SequenceGeneric
public import Idempotent_Ultrafilters.OrderContinuum
public import Idempotent_Ultrafilters.CutSmall

/-!
# First occurrences in a generic sequence

Ordering the alphabet by first occurrence discards repetitions without
modifying the forcing. A non-strict initial segment is covered by the
values of the generic function up to any appearance of its last point.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M : Set V} {A d f : V}

private def Before (d f x y : V) :=
  ∀ j ∈ d, ZFSet.pair j y ∈ f → ∃ i ∈ d, i ⊆ j ∧ ZFSet.pair i x ∈ f

private theorem first_hit (od : d.IsOrdinal) (B : V) (ne : ∃ x, x ∈ B)
    (surj : ∀ x ∈ B, ∃ i ∈ d, ZFSet.pair i x ∈ f) :
    ∃ i ∈ d, ∃ x ∈ B, ZFSet.pair i x ∈ f ∧
      ∀ y ∈ B, ∀ j ∈ d, ZFSet.pair j y ∈ f → i ⊆ j := by
  let U := {i : V | i ∈ d ∧ ∃ x ∈ B, ZFSet.pair i x ∈ f}
  obtain ⟨a,ha⟩ := ne
  obtain ⟨j,hj,ej⟩ := surj a ha
  obtain ⟨i,⟨hi,x,hx,ex⟩,min⟩ := ZFSet.mem_wf.has_min U ⟨j,hj,a,ha,ej⟩
  exact ⟨i,hi,x,hx,ex,fun y hy k hk e =>
    ((od.mem hk).notMem_iff_subset (od.mem hi)).mp (min k ⟨hk,y,hy,e⟩)⟩

theorem short_of_onto (h : TransitiveZF M) (ma : A ∈ M) (md : d ∈ M) (od : d.IsOrdinal)
    (sm : ∀ i ∈ d, SmallSet M i) (mf : f ∈ M) (fn : Functional f)
    (surj : ∀ x ∈ A, ∃ i ∈ d, ZFSet.pair i x ∈ f) :
    ∃ L ∈ M, ShortOrder M A L := by
  have test : Definable M fun v : Env 2 => Before d f (v 0) (v 1) := by
    unfold Before
    apply Tower.ball h (Term.param md)
    have j := first M 2
    apply ((Term.param mf).relation j (Term.var M (2 : Fin 3)) h).imp
    apply Tower.bex h (Term.param md)
    have i := first M 3
    exact (Tower.sub h i j.weaken).and
      ((Term.param mf).relation i (Term.var M (2 : Fin 4)) h)
  obtain ⟨L,ml,el⟩ := relation_set h ma ma test
  have rel {x y} (hx : x ∈ A) (hy : y ∈ A) : ZFSet.pair x y ∈ L ↔ Before d f x y := by
    rw [el]
    constructor
    · rintro ⟨_,_,_,_,p,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact p
    · exact fun p => ⟨_,hx,_,hy,p,rfl⟩
  refine ⟨L,ml,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy xy yx
    obtain ⟨i,hi,x',ex',ei,mi⟩ := first_hit (f := f) od {x}
      ⟨x,ZFSet.mem_singleton.mpr rfl⟩ (fun _ e => surj _ ((ZFSet.mem_singleton.mp e).symm ▸ hx))
    obtain rfl := ZFSet.mem_singleton.mp ex'
    obtain ⟨j,hj,ji,ej⟩ := (rel hy hx).mp yx i hi ei
    obtain ⟨k,hk,kj,ek⟩ := (rel hx hy).mp xy j hj ej
    have ik := mi _ (ZFSet.mem_singleton.mpr rfl) k hk ek
    obtain rfl := subset_antisymm ji (fun _ e => kj (ik e))
    exact fn ei ej
  · intro x hx y hy z hz xy yz
    apply (rel hx hz).mpr
    intro k hk ek
    obtain ⟨j,hj,jk,ej⟩ := (rel hy hz).mp yz _ hk ek
    obtain ⟨i,hi,ij,ei⟩ := (rel hx hy).mp xy _ hj ej
    exact ⟨i,hi,fun _ e => jk (ij e),ei⟩
  · intro B _ ba ne
    obtain ⟨i,hi,x,hx,ei,mi⟩ := first_hit (f := f) od B ne (fun y ey => surj y (ba ey))
    exact ⟨x,hx,fun y hy => (rel (ba hx) (ba hy)).mpr
      (fun j hj ej => ⟨i,hi,mi y hy j hj ej,ei⟩)⟩
  · intro y hy
    obtain ⟨j,hj,ej⟩ := surj y hy
    let S := ZFSet.sep (fun x => ZFSet.pair x y ∈ L) A
    have small : SmallSet M S := by
      apply ((sm j hj).insert h (h.transitive md hj)).of_cover h mf fn
      intro x ex
      obtain ⟨hx,e⟩ := ZFSet.mem_sep.mp ex
      obtain ⟨i,hi,ij,ei⟩ := (rel hx hy).mp e j hj ej
      exact ⟨i,ZFSet.mem_insert_iff.mpr ((od.mem hi).eq_or_mem_of_subset (od.mem hj) ij),ei⟩
    obtain ⟨g,mg,fg,eg⟩ := small
    exact ⟨g,mg,fg,fun x hx e => eg x (ZFSet.mem_sep.mpr ⟨hx,e⟩)⟩

variable {G : Set (P M A)}

theorem short_order (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G) :
    ∃ L ∈ (site h ma).ext G, ShortOrder ((site h ma).ext G) A L := by
  let S := site h ma
  have inc := S.includes h hg.1
  refine short_of_onto (S.generic_extension h hg) (inc ma) (indices_mem h ma hg)
    (length_ordinal h ma (Subtype.val : G → P M A)) ?_ (graph_mem h ma hg)
    (functional h ma hg) (onto h ma hg)
  intro i hi
  obtain ⟨p,ep⟩ := mem_length.mp hi
  have v := (p.val.valid h ma)
  obtain ⟨f,mf,fn,ef⟩ := v.small.subset (v.ord.subset_of_mem ep)
  exact ⟨f,inc mf,fn,ef⟩

theorem extension (h : TransitiveZF M) (hc : DependentChoice M) (ht : Cover M)
    {G : Set (P M (family (reals M)))} (hg : (site h (reals_mem h)).GroundGeneric G) :
    let N := (site h (reals_mem h)).ext G
    TransitiveZF N ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) ∧ InternalChoice N ∧
      ContinuumHypothesis N := by
  let S := site h (reals_mem h)
  have hn := S.generic_extension h hg
  have eq := S.no_reals h hc (closed h hc (reals_mem h)) hg
  have short : ShortReals (S.ext G) := by
    unfold ShortReals
    rw [← eq]
    exact short_order h (reals_mem h) hg
  exact ⟨hn,S.includes h hg.1,eq,S.ordinals h hg.1,
    (S.preserve_cover h hg ht).choice hn (short.orders.realChoice hn),uncountable_reals hn,short⟩

end Idempotent_Ultrafilters.Universe.SequenceSite
