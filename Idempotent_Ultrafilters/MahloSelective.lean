module

public import Idempotent_Ultrafilters.MahloTrace
public import Idempotent_Ultrafilters.MahloReflectionRelation
public import Idempotent_Ultrafilters.MahloTables
public import Idempotent_Ultrafilters.MahloBook
public import Idempotent_Ultrafilters.SelectiveSelector
public import Idempotent_Ultrafilters.MahloGeneric
public import Idempotent_Ultrafilters.SelectiveNotGeneric

/-! # Selective ultrafilters at a Mahlo collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

noncomputable section


variable {M D : Set V} {K t B : V} {G : Set (P K)}

/-- On arbitrarily high inaccessible initial segments the trace of a prescribed
set belongs to the corresponding initial generic extension. -/
theorem reflect_trace (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Tower.Mahlo M K) (mb : B ∈ (site h e.height).ext G) (ht : t ∈ K) :
    ∃ a ∈ K, t ∈ a ∧ ∃ D', ∃ e' : InaccessibleCut M D' a, D' ⊆ D ∧
      ∃ b ∈ (site h e'.height).ext (trace a G), ∀ y ∈ D', y ∈ b ↔ y ∈ B := by
  let S := site h e.height
  obtain ⟨d,md,ed⟩ := e.internal
  obtain ⟨x,mx,rfl⟩ := (S.mem_ext G _).mp mb
  obtain ⟨R,mr,er⟩ := Reflection.requests e h md mx
  obtain ⟨a,ha,ta,D',e',_,inc,cap⟩ := m.reflect_relation_above e h hc mr ht
  obtain ⟨d',md',ed'⟩ := e'.internal
  let T := site h e'.height
  have tg := trace_generic h e.height e'.height (e.ordinal.subset_of_mem ha) hg
  have hn := T.generic_extension h tg
  have sub := T.includes h tg.1
  obtain ⟨A,ma,ea⟩ := relation_set h S.inside md'
    (R := fun p y => S.memberAt p (S.standard y) x)
    (S.memberAt_def h (first M 1) (S.standard_term h (first M 0).weaken) (Term.param mx))
  have defn : Definable (T.ext (trace a G)) (fun v : Env 1 =>
      ∃ p ∈ T.labels (trace a G), ZFSet.pair p (v 0) ∈ A) := by
    apply Tower.bex hn (Term.param (T.generic_mem h tg.1))
    exact (Term.param (sub ma)).relation (first _ 1) (first _ 0).weaken hn
  obtain ⟨b,mb,eb⟩ := defn.separate hn (sub md')
  refine ⟨a,ha,ta,D',e',inc,b,mb,fun y my => ?_⟩
  have dy := (ed' _).mpr my
  have labels : T.labels (trace a G) = T.carrier ∩ S.labels G :=
    trace_labels h e.height e'.height G
  constructor
  · intro yb
    obtain ⟨p,hp,pt⟩ := ((eb _).mp yb).2
    rw [labels] at hp
    obtain ⟨⟨q,hq⟩,rfl⟩ := ZFSet.mem_range.mp (ZFSet.mem_inter.mp hp).2
    obtain ⟨u,_,v,_,mem,eq⟩ := (ea _).mp pt
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact (Reflection.value_iff S h hg mx (e'.part my) hq (Or.inl mem)).mpr mem
  · intro yb
    obtain ⟨p,hp,cp,dec⟩ := Reflection.hit e h hg mx e' ha inc ed er cap my
    have yes := (Reflection.value_iff S h hg mx (e'.part my) hp dec).mp yb
    have lp : S.code p ∈ T.labels (trace a G) := by
      rw [labels]
      exact ZFSet.mem_inter.mpr ⟨cp,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩⟩
    exact (eb _).mpr ⟨dy,_,lp,(ea _).mpr ⟨_,S.point p,_,dy,yes,rfl⟩⟩

variable {U : Mixed.Family}

theorem selective_localized (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Tower.Mahlo M K) (mu : family U ∈ (site h e.height).ext G)
    (su : SelectiveOn ((site h e.height).ext G) U) : Localized e h G U := by
  let S := site h e.height
  have outer := models e h hc hg
  obtain ⟨R,mr,fr,sel⟩ := SelectiveSelector.exists_graph outer.outer outer.choice mu su
  obtain ⟨d,md,ed⟩ := e.internal
  obtain ⟨B,mb,code⟩ := MahloBook.encode outer.outer (S.includes h hg.1 md)
    (S.generic_mem h hg.1) mr fr
  intro t ht
  obtain ⟨a,ha,ta,D',e',inc,b,mB,tr⟩ := reflect_trace e h hc hg m mb ht
  obtain ⟨d',md',ed'⟩ := e'.internal
  let T := site h e'.height
  have tg := trace_generic h e.height e'.height (e.ordinal.subset_of_mem ha) hg
  have hn := T.generic_extension h tg
  have sub := trace_subset h e.height e'.height hg
  have lm := T.includes h tg.1
  have sd : d' ⊆ d := fun y hy => (ed y).mpr (inc ((ed' _).mp hy))
  obtain ⟨R',mr',fr',agree⟩ := MahloBook.reconstruct hn sub (lm T.inside) (lm md') sd
    (T.generic_mem h tg.1) mB code
    (fun X hx => by rw [← (sel X hx).1]; exact real_subset_omega _)
    (fun t mt n mn => tr _ (ordered_mem e'.core ((ed' _).mp mt)
      (e'.core.transitive e'.core.infinity mn)))
    (fun X hx => by
      obtain ⟨w,mw,rd,good⟩ := core_real_table e' h hc tg hx
      exact ⟨w,(ed' w).mpr mw,good,rd⟩)
    (fun _ _ ht _ _ => (table_reads_trace h e.height e'.height G ht).mpr)
  exact ⟨a,ha,ta,sel.restrict hn sub su.1 mr' fr' agree⟩

/-- In the collapse of a Mahlo cardinal every selective ultrafilter of
the extension is generic over the least real and ordinal preserving model. -/
theorem selective_generic (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Tower.Mahlo M K) (mu : family U ∈ (site h e.height).ext G)
    (su : SelectiveOn ((site h e.height).ext G) U) :
    ∃ F : Set (Reservoir (RelativeL.overReals ((site h e.height).ext G))),
      Generic F ∧ genericFamily F = U :=
  generic_of_localized e h hm hc hg su (selective_localized e h hc hg m mu su)

/-- Over a constructible ground this also characterizes the Mahlo case. -/
theorem mahlo_iff_selective_generic (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (l : RelativeL.build M ∅ = M) :
    let W := (site h e.height).ext G
    Tower.Mahlo M K ↔ ∀ U, family U ∈ W → SelectiveOn W U →
      ∃ F : Set (Reservoir (RelativeL.overReals W)), Generic F ∧ genericFamily F = U := by
  intro W
  refine ⟨fun m _ mu su => selective_generic e h hm hc hg m mu su,fun gen => ?_⟩
  by_contra bad
  obtain ⟨p,mp,sp,ng,_⟩ := selective_not_generic e h hm hc hg l bad
  exact ng (gen p mp sp)

end

end Idempotent_Ultrafilters.Universe.Collapse
