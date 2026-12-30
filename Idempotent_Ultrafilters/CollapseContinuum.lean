module

public import Idempotent_Ultrafilters.CollapseContinuumOrder
public import Idempotent_Ultrafilters.CollapseCount
public import Idempotent_Ultrafilters.CollapseModels

/-!
# The continuum in the full collapse

Within the full extension a single ground set of tables and the generic
labels suffice to recognize membership of a real in each earlier stage.
This supplies an internal exhaustion, not just an external union of
countable real domains. The height is the first uncountable ordinal and
the real domain has a well-order with countable initial segments.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D W : Set V} {K a U T X : V} {G : Set (P K)}

def TableSet (M : Set V) (X T : V) : Prop :=
  ∀ t, t ∈ T ↔ t ∈ M ∧ ∀ z ∈ t, ∃ p ∈ X, ∃ i ∈ ZFSet.omega, ZFSet.pair p i = z

theorem tables (h : TransitiveZF M) (mx : X ∈ M) :
    ∃ T ∈ M, TableSet M X T := by
  obtain ⟨B,mb,eb⟩ := cross_mem h mx h.infinity
  obtain ⟨T,mt,et⟩ := h.power _ mb
  refine ⟨T,mt,fun t => (et t).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun sub z hz => (eb z).mp (sub hz),fun e z hz => (eb z).mpr (e z hz)⟩

def atStage (U T a x : V) : Prop :=
  ∃ t ∈ T, ∀ i ∈ ZFSet.omega, i ∈ x ↔
    ∃ p ∈ U, (∀ z ∈ p, Row a z) ∧ ZFSet.pair p i ∈ t

theorem atStage_def (h : TransitiveZF W) (mu : U ∈ W) (mt : T ∈ W)
    {k : ℕ} {a x : Env k → V} (ha : Term W a) (hx : Term W x) :
    Definable W fun v => atStage U T (a v) (x v) := by
  unfold atStage
  apply Tower.bex h (Term.param mt)
  have t := first W k
  apply Tower.ball h (Term.param h.infinity)
  have i := first W (k+1)
  apply (i.mem hx.weaken.weaken).iff
  apply Tower.bex h (Term.param mu)
  have p := first W (k+2)
  refine Definable.and ?_ (t.weaken.weaken.relation p i.weaken h)
  apply Tower.ball h p
  have z := first W (k+3)
  unfold Row
  apply Tower.bex h ha.weaken.weaken.weaken.weaken
  have r := first W (k+4)
  apply Tower.bex h (Term.param h.infinity)
  have j := first W (k+5)
  apply Tower.bex h r.weaken
  exact ((r.weaken.weaken.pair j.weaken h).pair (first W (k+6)) h).eq
    z.weaken.weaken.weaken

private theorem table_value (h : TransitiveZF W) {x t : V}
    (mu : U ∈ W) (mt : t ∈ W) (sx : x ⊆ ZFSet.omega) (he : TableReads U t x) : x ∈ W := by
  have d : Definable W fun v : Env 1 => ∃ p ∈ U, ZFSet.pair p (v 0) ∈ t := by
    apply Tower.bex h (Term.param mu)
    exact (Term.param mt).relation (first W 1) (first W 0).weaken h
  obtain ⟨y,my,ey⟩ := d.separate h h.infinity
  have eq : y = x := by
    apply ZFSet.ext
    intro i
    rw [ey]
    exact ⟨fun hu => (he i hu.1).mpr hu.2,fun hi => ⟨sx hi,(he i (sx hi)).mp hi⟩⟩
  exact eq ▸ my

/-- Testing membership in an arbitrary coordinate subextension,
using one fixed set of tables for the whole forcing. -/
theorem atStage_iff (h : TransitiveZF M) (mk : K ∈ M)
    (hg : (site h mk).GroundGeneric G) (ht : TableSet M (site h mk).carrier T)
    (ma : a ∈ M) (ha : a ⊆ K) {x : V} (sx : x ⊆ ZFSet.omega) :
    atStage ((site h mk).labels G) T a x ↔
      x ∈ (site h ma).ext (trace a G) := by
  let S := site h mk
  let A := site h ma
  have ag := trace_generic h mk ma ha hg
  have row {p : V} (hp : p ∈ S.labels G) : (∀ z ∈ p, Row a z) ↔ p ∈ A.carrier := by
    obtain ⟨⟨q,_⟩,rfl⟩ := ZFSet.mem_range.mp hp
    rw [A.elements]
    exact supported q rfl
  have labels : A.labels (trace a G) = A.carrier ∩ S.labels G := trace_labels h mk ma G
  have test (t : V) : (∀ i ∈ ZFSet.omega, i ∈ x ↔
      ∃ p ∈ S.labels G, (∀ z ∈ p, Row a z) ∧ ZFSet.pair p i ∈ t) ↔
      TableReads (A.labels (trace a G)) t x := by
    rw [labels]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨p,hp,rows,r⟩
      exact ⟨p,ZFSet.mem_inter.mpr ⟨(row hp).mp rows,hp⟩,r⟩
    · rintro ⟨p,hp,r⟩
      obtain ⟨eq,mp⟩ := ZFSet.mem_inter.mp hp
      exact ⟨p,mp,(row mp).mpr eq,r⟩
  constructor
  · rintro ⟨t,mt,read⟩
    exact table_value (A.generic_extension h ag) (A.generic_mem h ag.1)
      (A.includes h ag.1 ((ht t).mp mt).1) sx ((test t).mp read)
  · intro mx
    obtain ⟨t,mt,st,read⟩ := A.ground_table h ag mx
    have sub : A.carrier ⊆ S.carrier := by
      intro p hp
      obtain ⟨q,rfl⟩ := (A.elements p).mp hp
      let c := Condition.includeRows ha (decode a q)
      apply (S.elements _).mpr
      refine ⟨(decode K).symm c,?_⟩
      change (decode K ((decode K).symm c)).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    refine ⟨t,(ht t).mpr ⟨mt,?_⟩,(test t).mpr read⟩
    intro z hz
    obtain ⟨p,hp,ev⟩ := st z hz
    exact ⟨_,sub hp,ev⟩

theorem continuum (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    ContinuumHypothesis ((site h e.height).ext G) := by
  let S := site h e.height
  have hw := S.generic_extension h hg
  have sub := S.includes h hg.1
  obtain ⟨T,mt,ht⟩ := tables h S.inside
  refine ⟨uncountable_reals hw,short_of_countable_stages hw (S.full_choice h hg.1 hw hc)
    (reals_mem hw) (sub e.height) e.ordinal (C := atStage (S.labels G) T)
    (fun ma mx => atStage_def hw (S.generic_mem h hg.1) (sub mt) ma mx) ?_ ?_ ?_⟩
  · intro a ha b hb ab x hx read
    have sx := (mem_internal_power.mp hx).2
    exact (atStage_iff h e.height hg ht (h.transitive e.height hb) (e.ordinal.subset_of_mem hb) sx).mpr
      (stage_up e h hg ha hb ab ((atStage_iff h e.height hg ht (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) sx).mp read))
  · intro x hx
    obtain ⟨A,ma,rfl⟩ := mem_family_iff.mp hx
    obtain ⟨a,ha,early⟩ := real_stage e h hc hg ma
    exact ⟨a,ha,(atStage_iff h e.height hg ht (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) (real_subset_omega A)).mpr early⟩
  · intro a ha
    obtain ⟨f,mf,fn,hit⟩ := stage_countable e h hc hg ha
    refine ⟨f,mf,fn,fun x hx => hit x ?_⟩
    obtain ⟨rx,read⟩ := ZFSet.mem_sep.mp hx
    have sx := (mem_internal_power.mp rx).2
    exact mem_internal_power.mpr ⟨(atStage_iff h e.height hg ht (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) sx).mp read,sx⟩

theorem first_uncountable_continuum (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    FirstUncountable W K ∧ ContinuumHypothesis W :=
  ⟨first_uncountable e h hc hg,continuum e h hc hg⟩

end Idempotent_Ultrafilters.Universe.Collapse
