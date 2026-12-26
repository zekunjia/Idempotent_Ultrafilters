module

public import Idempotent_Ultrafilters.SampleBoard
public import Idempotent_Ultrafilters.UniformBooks
public import Idempotent_Ultrafilters.InnerSmallBase
public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.CoreEnumerate
public import Idempotent_Ultrafilters.CollapseStages
public import Idempotent_Ultrafilters.CollapseIntermediate

/-!
# Indexed decision boards in a collapse extension

All three enumerations live in the outer extension. The dense book in
an intermediate model is bounded by a power set in any earlier stage
containing the model, not by a power set in the outer extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {W B : Set V} {I : Type} [Preorder I]

/-- Turn a possibly partial covering graph into a total enumeration with
no extraneous values. -/
theorem SmallSet.listing {A a : V} (hs : SmallSet W A) (h : TransitiveZF W)
    (hc : DependentChoice W) (ha : A ∈ W) (h₀ : a ∈ A) :
    ∃ f : ℕ → V, omegaGraph f ∈ W ∧ (∀ n, f n ∈ A) ∧ ∀ z ∈ A, ∃ n, f n = z := by
  obtain ⟨g,hg,hf,cover⟩ := hs
  let R (n : ℕ) (z : V) := z ∈ A ∧ (applyGraph g (nat n) ∈ A → z = applyGraph g (nat n))
  have d : Definable W fun v : Env 2 => R (num (v 0)) (v 1) := by
    have t := (Term.param hg).app ((first W 1).num h) h (fun _ _ => hf)
    have z := Term.var W (1 : Fin 2)
    exact (z.mem (Term.param ha)).and ((t.mem (Term.param ha)).imp (z.eq t))
  have total (n : ℕ) : ∃ z ∈ W, R n z := by
    by_cases e : applyGraph g (nat n) ∈ A
    · exact ⟨_,h.transitive ha e,e,fun _ => rfl⟩
    · exact ⟨_,h.transitive ha h₀,h₀,fun e' => (e e').elim⟩
  obtain ⟨f,hm,hr⟩ := choose_sequence h hc d total
  refine ⟨f,hm,fun n => (hr n).1,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := cover z hz
  have e := hf.apply_eq hi
  exact ⟨i,((hr i).2 (e.symm ▸ hz)).trans e⟩

theorem Sample.Board.of_small [Nonempty I] (hb : TransitiveZF B) (hw : TransitiveZF W)
    (hc : DependentChoice W) (sub : B ⊆ W) (S : Site B I) (hs : SmallSet W S.carrier)
    {P : V} (hp : ∀ d, d ∈ P ↔ d ∈ B ∧ d ⊆ S.carrier) (sp : SmallSet W P)
    (N : SampleNames S) {z L : V} (hz : z ∈ N.labels) (hL : L ∈ B)
    {label : ℕ → V} (hl : omegaGraph label ∈ W) (entry : ∀ i, label i ∈ N.labels)
    (full : ∀ x ∈ N.labels, ∃ i, label i = x) :
    ∃ b : Sample.Board N, b.Indexed W ∧ b.maskLabel = z ∧ b.positive = L ∧ b.label = label := by
  obtain ⟨f,mf,hf,all⟩ := hs.listing hw hc (sub S.inside) (S.point (Classical.arbitrary I))
  choose p ep using fun i => (S.elements _).mp (hf i)
  have onto : Function.Surjective p := by
    intro q
    obtain ⟨i,hi⟩ := all _ (S.point q)
    exact ⟨i,S.inj ((ep i).trans hi)⟩
  obtain ⟨D,hd,ed⟩ := Universe.Board.dense_book S hb
  have ds : SmallSet W D := sp.subset fun d e =>
    (hp d).mpr ⟨((ed d).mp e).1,((ed d).mp e).2.1⟩
  have hd₀ : S.carrier ∈ D := (ed _).mpr ⟨S.inside,fun _ e => e,fun q => ⟨q,S.point q,le_rfl⟩⟩
  obtain ⟨t,mt,ht,hit⟩ := ds.listing hw hc (sub hd) hd₀
  have refines (u : V) (hu : u ∈ B) (d : Dense {q | S.code q ∈ u}) :
      ∃ i, ∀ q, S.code q ∈ t i → S.code q ∈ u := by
    obtain ⟨C,mC,eC⟩ := ((first B 0).mem (Term.param hu)).separate hb S.inside
    have dc : Dense {q | S.code q ∈ C} := by
      intro q
      obtain ⟨r,hr,rq⟩ := d q
      exact ⟨r,(eC _).mpr ⟨S.point r,hr⟩,rq⟩
    obtain ⟨i,ei⟩ := hit C ((ed C).mpr ⟨mC,fun _ he => ((eC _).mp he).1,dc⟩)
    exact ⟨i,fun _ he => ((eC _).mp (ei ▸ he)).2⟩
  refine ⟨⟨p,onto,label,entry,full,z,hz,L,hL,t,fun i => ((ed _).mp (ht i)).1,
    fun i => ((ed _).mp (ht i)).2.2,refines⟩,⟨?_,hl,mt⟩,rfl,rfl,rfl⟩
  change omegaGraph (fun i => S.code (p i)) ∈ W
  rwa [show (fun i => S.code (p i)) = f from funext ep]

namespace Collapse

variable {M D : Set V} {K a : V} {G : Set (P K)}

namespace Intermediate

variable {e : InaccessibleCut M D K} {h : TransitiveZF M}

theorem board_given (m : Intermediate e h G B)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    [Nonempty I] (S : Site B I)
    {C : V} (hC : C ∈ D) (sub : S.carrier ⊆ C)
    (N : SampleNames S) {z L : V} (hz : z ∈ N.labels) (hL : L ∈ B)
    {label : ℕ → V} (hl : omegaGraph label ∈ (site h e.height).ext G)
    (entry : ∀ i, label i ∈ N.labels) (full : ∀ x ∈ N.labels, ∃ i, label i = x) :
    let W := (site h e.height).ext G
    ∃ b : Sample.Board N, b.Indexed W ∧ b.maskLabel = z ∧ b.positive = L ∧ b.label = label := by
  obtain ⟨a,ha,incl⟩ := m.below
  let T := site h (h.transitive e.height ha)
  have hg' := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have sb := trace_subset h e.height (h.transitive e.height ha) hg
  have hb := T.generic_extension h hg'
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have bound := T.core_ground e h (e.carrier h ha) hg' hC
  obtain ⟨P,hp,ep⟩ := hb.power _ (incl (m.base (e.part hC)))
  have power := T.core_power e h (e.carrier h ha) hg' bound hp ep
  have small := T.small_core_value e h hg' hw sb (fun _ hx => core_small e h hc hg hx) power
  obtain ⟨Q,_,eq⟩ := m.zf.power _ S.inside
  have sq : SmallSet ((site h e.height).ext G) Q := by
    apply small.subset
    intro x hx
    obtain ⟨hm,hs⟩ := (eq _).mp hx
    exact (ep x).mpr ⟨incl hm,fun _ hy => sub (hs hy)⟩
  exact Sample.Board.of_small m.zf hw dc (m.sub hg) S ((core_small e h hc hg hC).subset sub)
    eq sq N hz hL hl entry full

theorem board_exists (m : Intermediate e h G B)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    [Nonempty I] (S : Site B I)
    {C : V} (hC : C ∈ D) (sub : S.carrier ⊆ C)
    (N : SampleNames S) {z L : V} (hz : z ∈ N.labels) (hL : L ∈ B)
    (hs : SmallSet ((site h e.height).ext G) N.labels) :
    let W := (site h e.height).ext G
    ∃ b : Sample.Board N, b.Indexed W ∧ b.maskLabel = z ∧ b.positive = L := by
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  obtain ⟨label,hl,entry,full⟩ := hs.listing hw dc (m.sub hg N.labels_mem) hz
  obtain ⟨b,ib,eb,lb,_⟩ := m.board_given hc hg S hC sub N hz hL hl entry full
  exact ⟨b,ib,eb,lb⟩

end Intermediate

theorem board_given (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    [Nonempty I] (S : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    {C : V} (hC : C ∈ D) (sub : S.carrier ⊆ C)
    (N : SampleNames S) {z L : V} (hz : z ∈ N.labels)
    (hL : L ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    {label : ℕ → V} (hl : omegaGraph label ∈ (site h e.height).ext G)
    (entry : ∀ i, label i ∈ N.labels) (full : ∀ x ∈ N.labels, ∃ i, label i = x) :
    let W := (site h e.height).ext G
    ∃ b : Sample.Board N, b.Indexed W ∧ b.maskLabel = z ∧ b.positive = L ∧ b.label = label :=
  (stage_intermediate e h hg ha).board_given hc hg S hC sub N hz hL hl entry full

theorem board_exists (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    [Nonempty I] (S : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    {C : V} (hC : C ∈ D) (sub : S.carrier ⊆ C)
    (N : SampleNames S) {z L : V} (hz : z ∈ N.labels)
    (hL : L ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    {V₀ : V} (hV : V₀ ∈ D) (sb : N.labels ⊆ V₀) :
    let W := (site h e.height).ext G
    ∃ b : Sample.Board N, b.Indexed W ∧ b.maskLabel = z ∧ b.positive = L :=
  (stage_intermediate e h hg ha).board_exists hc hg S hC sub N hz hL
    ((core_small e h hc hg hV).subset sb)

end Collapse

end Idempotent_Ultrafilters.Universe
