module

public import Idempotent_Ultrafilters.DyadicName
public import Idempotent_Ultrafilters.MassFair
public import Idempotent_Ultrafilters.MassRealize
public import Idempotent_Ultrafilters.CollapseMassSize
public import Idempotent_Ultrafilters.CompareStage
public import Idempotent_Ultrafilters.CompareRecode
public import Idempotent_Ultrafilters.RelativeLReals

/-! # Inner approximation of all sets of reals in the collapse models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Mass

variable {M N D : Set V} {K : V} {G : Set (P K)} {A : Mixed.Family}

/-- A prefix law admitting a realization in any intermediate model
containing its real parameter. -/
def ReadableLaw (w : Dyadic.Weights) (z : Set ℕ) :=
  ∀ {N : Set V} (hn : TransitiveZF N), InternalChoice N → z ∈ reals N →
    ∀ H, ∀ mh : H ∈ N, ∃ v, ∃ hv : Charge N (world N H) v,
      Dyadic.Realized (Mass.space hn mh hn.empty hv) (Space.digits N H) w

private theorem weighted_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (cn : InternalChoice N)
    {w : Dyadic.Weights} {z : Set ℕ} (law : ReadableLaw w z) (mz : z ∈ reals N)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ a X, ZFSet.pair a (real X) ∈ (site h e.height).ext G →
      (X ∈ A ↔ φ.sat ((site h e.height).ext G) (args x (ZFSet.pair a (real X))))) :
    Dyadic.Weighted ((site h e.height).ext G) A w := by
  have mo := models e h hc hg
  obtain ⟨H,mh,her⟩ := hered_set m.zf
  obtain ⟨v,hw,ev⟩ := law m.zf cn mz H mh
  let d := Mass.space m.zf mh m.zf.empty hw
  obtain ⟨_,sc⟩ := mass_size e h hc hg m cn mh her (ZFSet.empty_subset H) d rfl
  have co := mass_cover e h hc hg m cn d.site.inside sc
  have sp := small_power_of_cover e h hc hg m d.site.inside co
  obtain ⟨C,mc,f,mf,cov⟩ := co
  obtain ⟨T,labels,read⟩ := Dyadic.name (d := d) (Space.digits_internal m.zf mh)
    (Space.digit_event (B := ∅) mh rfl)
  obtain ⟨u,mu,response⟩ := Dyadic.response labels
  obtain ⟨ψ,hψ⟩ := possible_formula φ
  obtain ⟨L,ml,el⟩ := d.site.sign_sets m.zf ψ (m.base e.height) mx mu
  refine Dyadic.weighted_of_decision cn (m.countable hm) mo.outer mo.choice (m.sub hg)
    sc sp ev labels read (ml true) ?_
  intro F hf hl
  have ex := m.extend_covered hc hg d.site mc mf cov hf hl
  have mx' := d.site.includes m.zf hf.1 mx
  have z := (d.site.mem_ext F _).mpr ⟨u,mu,rfl⟩
  obtain ⟨a,ea⟩ := response F hf
  rw [el F hf true,hψ _ ex.zf K (ex.base e.height) x mx' _ z,
    ex.transfer hm hc hg φ mx' z,ea,he a _ (ea ▸ ex.sub hg z)]
  simp

/-- For every family belonging to the hereditary ordinal-real hull,
both signs are approximated by internal closed sets. -/
theorem inner_weighted (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {w : Dyadic.Weights} {z : Set ℕ} (law : ReadableLaw w z)
    (mz : z ∈ reals ((site h e.height).ext G)) :
    let W := (site h e.height).ext G
    ∀ A, family A ∈ realInner W → Dyadic.Weighted (realInner W) A w := by
  intro W A ma
  have mo := models e h hc hg
  let R (v : Env 1) := ∃ a ∈ W, ∃ b ∈ W, ZFSet.pair a b = v 0 ∧ b ∈ family A
  have test : Named W (seedParams W) R := by
    apply Named.someValue
    apply Named.someValue
    have t := top W (seedParams W) 2
    exact ((((top W (seedParams W) 1).weaken.pair t mo.outer).eq
      (top W (seedParams W) 0).weaken.weaken)).and (t.mem (hull_expr (inner_hull ma)))
  obtain ⟨x,hx,φ,hφ⟩ := pack_named mo.outer seedParams.empty seedParams.pair test
  obtain ⟨a,ha,mp⟩ := parameter_stage e h hc hg
    ⟨ordered_mem mo.outer hx.1 (mem_reals.mp mz),seedParams.pair _ hx _ ⟨mz,seedParams.real mz⟩⟩
  have m := stage_intermediate e h hg ha
  obtain ⟨mx,mr⟩ := seedParams.components m.zf mp
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have cn := (site h (h.transitive e.height ha)).full_choice h ag.1 m.zf hc
  have reg : Dyadic.Weighted W A w := by
    refine weighted_stage e h hm hc hg m cn law mr mx φ ?_
    intro p X mp
    refine Iff.trans ?_ (hφ _ mp)
    obtain ⟨v,mv⟩ := descend_pair mo.outer (insert_mem mo.outer mp mo.outer.empty)
      (ZFSet.mem_insert _ _)
    constructor
    · exact fun e => ⟨_,v,_,mv,rfl,mem_family.mpr e⟩
    · rintro ⟨y,_,z,_,eq,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact mem_family.mp e
  exact reg.transfer mo.outer mo.lower mo.reals_eq.symm

theorem inner_regular (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ A, family A ∈ realInner W → Dyadic.Regular (realInner W) A := by
  intro W A ma
  have law : ReadableLaw Dyadic.uniform ∅ := by
    intro N hn cn _ H mh
    obtain ⟨v,hv,iv⟩ := Invariant.base hn cn mh
    let d := Mass.space hn mh hn.empty hv
    have fair : d.Fair (Space.digits N H) := Space.fair_digits mh rfl rfl (iv ∅)
    exact ⟨v,hv,fair⟩
  exact (Dyadic.weighted_uniform _ A).mp (inner_weighted e h hm hc hg law
    (empty_real (models e h hc hg).outer) A ma)

theorem over_reals_regular (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := RelativeL.overReals ((site h e.height).ext G)
    ∀ A, family A ∈ N → Dyadic.Regular N A := by
  intro N A ma
  have mo := models e h hc hg
  have n := RelativeL.least_reals mo.outer
  have r := inner_regular e h hm hc hg A (n.least _ (RealModel.inner mo.outer) ma)
  exact r.transfer mo.lower n.zf (mo.reals_eq.trans n.same.symm)

end Idempotent_Ultrafilters.Universe.Collapse
