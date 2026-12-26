module

public import Idempotent_Ultrafilters.CollapseIntermediate
public import Idempotent_Ultrafilters.CompareReservoir
public import Idempotent_Ultrafilters.RawIsomorphism
public import Idempotent_Ultrafilters.UniverseOrderAbsolute
public import Idempotent_Ultrafilters.UniverseWellOrder

/-!
# Recoding an intermediate forcing by small ground labels

The carrier of the order may contain new sets. Choose the least
representative of each label in a ground well-order of a covering set.
These choices define an isomorphism on codes in the intermediate model;
the preorder of actual conditions need not be changed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N D : Set V} {K a : V} {I J : Type} [Preorder I] [Preorder J]

theorem Site.recode (S : Site N I) (h : TransitiveZF M) (hc : InternalChoice M)
    (hn : TransitiveZF N) (sub : M ⊆ N) {A : V} (ha : A ∈ M) {f : V → V}
    (hf : Endomap N f) (cov : ∀ x ∈ S.carrier, ∃ a ∈ A, f a = x) :
    ∃ T : Site N I, T.carrier ⊆ A ∧ S.GroundIso T (OrderIso.refl I) := by
  obtain ⟨L,hl,ord⟩ := hc.wellOrder h ha
  let least (x : V) := ∀ y ∈ A, f y = f x → ZFSet.pair x y ∈ L
  have exists_rep (p : I) : ∃ x ∈ A, f x = S.code p ∧ least x := by
    let F := ZFSet.sep (fun y => f y = S.code p) A
    have fs : F ⊆ A := fun _ z => (ZFSet.mem_sep.mp z).1
    obtain ⟨x,hx,ex⟩ := cov _ (S.point p)
    obtain ⟨y,hy,lt⟩ := ord.external_least h ha hl fs ⟨x,ZFSet.mem_sep.mpr ⟨hx,ex⟩⟩
    have ey := (ZFSet.mem_sep.mp hy).2
    exact ⟨y,fs hy,ey,fun z hz ez => lt _ (ZFSet.mem_sep.mpr ⟨hz,ez.trans ey⟩)⟩
  choose c inside decode minimal using exists_rep
  have d : Definable N (fun v : Env 1 => f (v 0) ∈ S.carrier ∧ least (v 0)) := by
    apply ((hf (first N 0)).mem (Term.param S.inside)).and
    unfold least
    apply Tower.ball hn (Term.param (sub ha))
    exact ((hf (first N 1)).eq (hf (first N 0).weaken)).imp
      ((Term.param (sub hl)).relation (first N 0).weaken (first N 1) hn)
  obtain ⟨C,hC,eC⟩ := d.separate hn (sub ha)
  have ec (z : V) : z ∈ C ↔ ∃ p, c p = z := by
    rw [eC]
    constructor
    · rintro ⟨hz,mz,lz⟩
      obtain ⟨p,ep⟩ := (S.elements _).mp mz
      have eq := (decode p).trans ep
      exact ⟨p,ord.antisymm _ (inside p) _ hz (minimal p _ hz eq.symm) (lz _ (inside p) eq)⟩
    · rintro ⟨p,rfl⟩
      exact ⟨inside p,by rw [decode]; exact S.point p,minimal p⟩
  let T : Site N I :=
    { carrier := C
      code := c
      inj := fun {p q} e => S.inj ((decode p).symm.trans ((congrArg f e).trans (decode q)))
      inside := hC
      elements := ec
      refines := fun x y => S.refines (f x) (f y)
      law := fun p q => by rw [decode,decode,S.law]
      test := fun hx hy => S.test (hf hx) (hf hy) }
  refine ⟨T,fun z hz => ((eC z).mp hz).1,?_⟩
  intro k x y hx hy
  apply ((hy.mem (Term.param hC)).and ((hf hy).eq hx)).congr
  intro v _
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨p,ep⟩ := (ec _).mp m
    exact ⟨p,(decode p).symm.trans ((congrArg f ep).trans e),ep⟩
  · rintro ⟨p,e,ep⟩
    exact ⟨(ec _).mpr ⟨p,ep⟩,(congrArg f ep).symm.trans ((decode p).trans e)⟩

namespace Collapse

variable {G : Set (P K)} {e : InaccessibleCut M D K} {h : TransitiveZF M}

/-- It suffices that a ground set in the cut maps onto the carrier
by an operation of the intermediate model. -/
theorem Intermediate.extend_covered (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (S : Site N I)
    {A : V} (ha : A ∈ D) {f : V → V} (hf : Endomap N f)
    (cov : ∀ x ∈ S.carrier, ∃ a ∈ A, f a = x)
    {H : Set I} (hh : S.GroundGeneric H) (hy : S.labels H ∈ (site h e.height).ext G) :
    Intermediate e h G (S.ext H) := by
  obtain ⟨T,ht,iso⟩ := S.recode h hc m.zf m.base (e.part ha) hf cov
  have sub := S.minimal m.zf ((site h e.height).generic_extension h hg) (m.sub hg) hy
  have mem := sub (S.map_labels T m.zf _ iso hh)
  rw [← S.map_ext T m.zf _ iso hh]
  exact m.extend hc hg T ha ht (S.map_generic T m.zf _ iso hh) mem

theorem Intermediate.extend_core (m : Intermediate e h G N) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (S : Site N I) (R : Site M J)
    {F : Set J} (hl : R.labels F ∈ N) (cov : R.CoreValue D F S.carrier)
    {H : Set I} (hh : S.GroundGeneric H) (hy : S.labels H ∈ (site h e.height).ext G) :
    Intermediate e h G (S.ext H) := by
  obtain ⟨A,ha,all⟩ := R.core_bound e cov
  exact m.extend_covered hc hg S ha (f := R.value F) (fun ht => R.value_term m.zf hl ht)
    all hh hy

theorem stage_extend_core (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    (S : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    (cov : (site h (h.transitive e.height ha)).CoreValue D (trace a G) S.carrier)
    {H : Set I} (hh : S.GroundGeneric H) (hy : S.labels H ∈ (site h e.height).ext G) :
    Intermediate e h G (S.ext H) := by
  let R := site h (h.transitive e.height ha)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  exact (stage_intermediate e h hg ha).extend_core hc hg S R (R.generic_mem h ag.1) cov hh hy

theorem stage_reservoir (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    {F : Set (Reservoir ((site h (h.transitive e.height ha)).ext (trace a G)))} (hf : Generic F)
    (hy : (reservoirSite (stage_zf e h hg ha)).labels F ∈ (site h e.height).ext G) :
    Intermediate e h G ((reservoirSite (stage_zf e h hg ha)).ext F) := by
  let R := site h (h.transitive e.height ha)
  let S := reservoirSite (stage_zf e h hg ha)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  apply stage_extend_core e h hc hg ha S _ (hf.ground _) hy
  apply R.core_real_family e h (e.carrier h ha) ag S.inside
  intro z hz
  obtain ⟨p,rfl⟩ := (S.elements _).mp hz
  exact ⟨p.val,rfl⟩

end Collapse

end Idempotent_Ultrafilters.Universe
