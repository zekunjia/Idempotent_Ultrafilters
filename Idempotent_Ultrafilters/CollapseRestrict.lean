module

public import Idempotent_Ultrafilters.CollapseSite
public import Idempotent_Ultrafilters.RawMinimal

/-!
# Restriction of the collapse to a subfamily of coordinates

A refinement of the restricted condition lifts by union, leaving all
assignments outside the subfamily unchanged. Thus ground dense sets lift
to ground dense requirements, and the original extension contains all
the evaluations in the smaller extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M : Set V} {K a : V} {G : Set (P K)}

def trace (a : V) (G : Set (P K)) : Set (P a) :=
  {p | ∃ q ∈ G, (decode a p).val = (decode K q).val}

namespace Condition

def restrict (a : V) (p : Condition K) : Condition a where
  val := ZFSet.sep (Row a) p.val
  fin := p.fin.subset fun _ hz => (ZFSet.mem_sep.mp hz).1
  graph := fun _ _ _ hy hz => p.graph (ZFSet.mem_sep.mp hy).1 (ZFSet.mem_sep.mp hz).1
  row := fun _ hz => (ZFSet.mem_sep.mp hz).2

theorem mem_restrict (p : Condition K) (z : V) :
    z ∈ (p.restrict a).val ↔ z ∈ p.val ∧ Row a z := ZFSet.mem_sep

theorem restricted_le (p : Condition K) (q : Condition a) :
    q.val ⊆ p.val ↔ p.restrict a ≤ q :=
  ⟨fun h z hz => (p.mem_restrict z).mpr ⟨h hz,q.row z hz⟩,
   fun h z hz => ((p.mem_restrict z).mp (h hz)).1⟩

def includeRows (e : a ⊆ K) (q : Condition a) : Condition K where
  val := q.val
  fin := q.fin
  graph := q.graph
  row := by
    intro z hz
    obtain ⟨X,hx,he⟩ := q.row z hz
    exact ⟨X,e hx,he⟩

/-- An overlapping entry has a key in the restricted coordinate set.
The new condition extends every entry with such a key. -/
theorem agree (p : Condition K) {q : Condition a} (he : q ≤ p.restrict a)
    {u y z : V} (hy : ZFSet.pair u y ∈ p.val) (hz : ZFSet.pair u z ∈ q.val) : y = z := by
  obtain ⟨X,hx,i,hi,b,hb,eq⟩ := q.row _ hz
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
  obtain ⟨Y,_,j,_,c,hc,eq'⟩ := p.row _ hy
  rw [ZFSet.pair_inj,ZFSet.pair_inj] at eq'
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq'
  exact q.graph (he ((p.mem_restrict _).mpr ⟨hy,_,hx,_,hi,_,hc,rfl⟩)) hz

theorem lift_refinement (e : a ⊆ K) (p : Condition K) (q : Condition a)
    (he : q ≤ p.restrict a) :
    ∃ s ≤ p, s.val = p.val ∪ q.val ∧ s.restrict a = q := by
  let s : Condition K :=
    { val := p.val ∪ q.val
      fin := (p.fin.union q.fin).subset (fun _ hz => ZFSet.mem_union.mp hz)
      graph := by
        intro u y z hy hz
        rcases ZFSet.mem_union.mp hy with hy|hy <;> rcases ZFSet.mem_union.mp hz with hz|hz
        · exact p.graph hy hz
        · exact p.agree he hy hz
        · exact (p.agree he hz hy).symm
        · exact q.graph hy hz
      row := fun z hz => (ZFSet.mem_union.mp hz).elim (p.row z) ((includeRows e q).row z) }
  refine ⟨s,fun _ hz => ZFSet.mem_union.mpr (Or.inl hz),rfl,inj ?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_restrict]
  constructor
  · rintro ⟨hz,hr⟩
    exact (ZFSet.mem_union.mp hz).elim (fun h => he ((p.mem_restrict _).mpr ⟨h,hr⟩)) id
  · exact fun hz => ⟨ZFSet.mem_union.mpr (Or.inr hz),q.row z hz⟩

end Condition

theorem mem_trace (e : a ⊆ K) (hg : IsFilter G) (p : P a) :
    p ∈ trace a G ↔ ∃ q ∈ G, (decode a p).val ⊆ (decode K q).val := by
  constructor
  · rintro ⟨q,hq,eq⟩
    exact ⟨q,hq,eq ▸ (fun _ h => h)⟩
  · rintro ⟨q,hq,hs⟩
    let r := (decode K).symm (Condition.includeRows e (decode a p))
    have eq : (decode K r).val = (decode a p).val := by
      dsimp only [r]
      rw [Equiv.apply_symm_apply]
      rfl
    have hqr : q ≤ r := by
      change (decode K r).val ⊆ (decode K q).val
      rwa [eq]
    exact ⟨r,hg.upward hq hqr,eq.symm⟩

theorem trace_filter (e : a ⊆ K) (hg : IsFilter G) : IsFilter (trace a G) := by
  constructor
  · obtain ⟨p,hp⟩ := hg.inhabited
    refine ⟨(decode a).symm (start a),(mem_trace e hg _).mpr ⟨p,hp,?_⟩⟩
    rw [Equiv.apply_symm_apply]
    exact fun z hz => (ZFSet.notMem_empty z hz).elim
  · intro p q hp hpq
    obtain ⟨r,hr,hs⟩ := (mem_trace e hg p).mp hp
    exact (mem_trace e hg q).mpr ⟨r,hr,fun _ h => hs (hpq h)⟩
  · intro p q hp hq
    obtain ⟨r,hr,hs⟩ := (mem_trace e hg p).mp hp
    obtain ⟨s,hs',ht⟩ := (mem_trace e hg q).mp hq
    obtain ⟨t,hu,htr,hts⟩ := hg.common hr hs'
    let u := (decode a).symm ((decode K t).restrict a)
    have eq : decode a u = (decode K t).restrict a := Equiv.apply_symm_apply _ _
    refine ⟨u,(mem_trace e hg _).mpr ⟨t,hu,?_⟩,?_,?_⟩
    · rw [eq]
      exact fun _ hz => (ZFSet.mem_sep.mp hz).1
    · change decode a u ≤ decode a p
      rw [eq,← Condition.restricted_le]
      exact fun _ hz => htr (hs hz)
    · change decode a u ≤ decode a q
      rw [eq,← Condition.restricted_le]
      exact fun _ hz => hts (ht hz)

/-- The lifted dense requirement asks only that the large condition
extend some member of the small dense set. In particular the small set
need not be closed under strengthening. -/
theorem restricted_dense (h : TransitiveZF M) (hk : K ∈ M) {a : V} (ha : a ∈ M)
    (e : a ⊆ K) {G : Set (P K)} (hg : (site h hk).GroundGeneric G)
    {B : V} (hb : B ∈ M)
    (den : ∀ p : Condition a, ∃ q : Condition a, q ≤ p ∧ q.val ∈ B) :
    ∃ p ∈ trace a G, (decode a p).val ∈ B := by
  have test : Definable M (fun v : Env 1 => ∃ z ∈ B,
      (∃ q : Condition a, q.val = z) ∧ z ⊆ v 0) := by
    apply Tower.bex h (Term.param hb)
    exact (condition_def h ha (first M 1)).and
      (Tower.sub h (first M 1) (first M 0).weaken)
  obtain ⟨D,hd,he⟩ := test.separate h (site h hk).inside
  have law (p : P K) : (site h hk).code p ∈ D ↔
      ∃ q : Condition a, q.val ∈ B ∧ q.val ⊆ (decode K p).val := by
    rw [he,and_iff_right ((site h hk).point p)]
    constructor
    · rintro ⟨_,hb',⟨q,rfl⟩,hs⟩
      exact ⟨q,hb',hs⟩
    · rintro ⟨q,hb',hs⟩
      exact ⟨_,hb',⟨q,rfl⟩,hs⟩
  have dense : Dense {p | (site h hk).code p ∈ D} := by
    intro p
    obtain ⟨q,hq,hb'⟩ := den ((decode K p).restrict a)
    obtain ⟨s,hs,eq,_⟩ := Condition.lift_refinement e (decode K p) q hq
    refine ⟨(decode K).symm s,(law _).mpr ⟨q,hb',?_⟩,?_⟩
    · rw [Equiv.apply_symm_apply,eq]
      exact fun _ hz => ZFSet.mem_union.mpr (Or.inr hz)
    · change decode K ((decode K).symm s) ≤ decode K p
      rwa [Equiv.apply_symm_apply]
  obtain ⟨p,hp,hd'⟩ := hg.2 D hd dense
  obtain ⟨q,hb',hs⟩ := (law p).mp hd'
  exact ⟨(decode a).symm q,(mem_trace e hg.1 _).mpr
    ⟨p,hp,by rwa [Equiv.apply_symm_apply]⟩,by rwa [Equiv.apply_symm_apply]⟩

theorem trace_generic (h : TransitiveZF M) (hk : K ∈ M) {a : V} (ha : a ∈ M)
    (e : a ⊆ K) {G : Set (P K)} (hg : (site h hk).GroundGeneric G) :
    (site h ha).GroundGeneric (trace a G) := by
  refine ⟨trace_filter e hg.1,fun B hb hd => restricted_dense h hk ha e hg hb ?_⟩
  intro p
  obtain ⟨q,hq,hs⟩ := hd ((decode a).symm p)
  change decode a q ≤ decode a ((decode a).symm p) at hs
  exact ⟨decode a q,by rwa [Equiv.apply_symm_apply] at hs,hq⟩

theorem trace_labels (h : TransitiveZF M) (hk : K ∈ M) {a : V} (ha : a ∈ M)
    (G : Set (P K)) :
    (site h ha).labels (trace a G) =
      (site h ha).carrier ∩ (site h hk).labels G := by
  apply ZFSet.ext
  intro z
  rw [Site.labels,ZFSet.mem_range,ZFSet.mem_inter,(site h ha).elements,Site.labels,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨p,q,hq,eq⟩,rfl⟩
    exact ⟨⟨p,rfl⟩,⟨⟨q,hq⟩,eq.symm⟩⟩
  · rintro ⟨⟨p,rfl⟩,⟨⟨q,hq⟩,eq⟩⟩
    exact ⟨⟨p,q,hq,eq.symm⟩,rfl⟩

theorem trace_subset (h : TransitiveZF M) (hk : K ∈ M) {a : V} (ha : a ∈ M)
    {G : Set (P K)} (hg : (site h hk).GroundGeneric G) :
    (site h ha).ext (trace a G) ⊆ (site h hk).ext G := by
  have hn := (site h hk).generic_extension h hg
  have sub := (site h hk).includes h hg.1
  have hm : (site h hk).labels G ∈ (site h hk).ext G := (site h hk).generic_mem h hg.1
  apply (site h ha).minimal h hn sub
  change (site h ha).labels (trace a G) ∈ (site h hk).ext G
  rw [trace_labels h hk ha G]
  obtain ⟨t,ht,he⟩ := ((first _ 0).mem (Term.param hm)).separate hn (sub (site h ha).inside)
  have eq : t = (site h ha).carrier ∩ (site h hk).labels G := by
    apply ZFSet.ext
    intro z
    rw [he,ZFSet.mem_inter]
  rwa [← eq]

end Idempotent_Ultrafilters.Universe.Collapse
