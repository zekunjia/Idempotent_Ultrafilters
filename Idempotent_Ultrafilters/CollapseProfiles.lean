module

public import Idempotent_Ultrafilters.RelGenericBound
public import Idempotent_Ultrafilters.RelGenericLaw
public import Idempotent_Ultrafilters.StrongCollapse

/-! # The signed-core bound for readings in the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

open Law MeasureTheory
open Rel.Profile

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

/-- Every pair in the signed core has a reading at a sufficiently late
stage. Different members can be read at different stages. -/
def StageReadings (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (G : Set (P K)) (a : V) (J : Mixed.Family) (L : Bool → V) (F : Tests) : Prop :=
  let W := (site h e.height).ext G
  ∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W, RelWitness L b A R →
    ∃ d, ∃ hd : d ∈ K, a ⊆ d ∧
      let B := (site h (h.transitive e.height hd)).ext (trace d G)
      A ∈ reals B ∧ ∃ w, family w ∈ B ∧ Mixed.FreeOn (reals B) w ∧
        (∃ s : Sample, R = agreement F s ∧ ListsFilter F s w) ∧
        ∀ q, Pinned W B J w q → (A ∈ q ↔ b = true)

/-- A mask and its agreement matrix can be read in an intermediate
model over the fixed stage. Only the matrix needs to be realized by
the external catalog; there is no internal enumeration assumption. -/
def ReadIn (e : InaccessibleCut M D K) (h : TransitiveZF M) (G : Set (P K))
    {a : V} (ha : a ∈ K) (J : Mixed.Family) (F : Tests)
    (b : Bool) (A R : Set ℕ) : Prop :=
  let W := (site h e.height).ext G
  ∃ B, Intermediate e h G B ∧
    (site h (h.transitive e.height ha)).ext (trace a G) ⊆ B ∧
    A ∈ reals B ∧ ∃ w, family w ∈ B ∧ Mixed.FreeOn (reals B) w ∧
      (∃ s : Sample, R = agreement F s ∧ ListsFilter F s w) ∧
      ∀ q, Pinned W B J w q → (A ∈ q ↔ b = true)

/-- A single ambient law, chosen before the ideal and the catalog.
Only the threshold for the stage readings depends on the ideal. -/
theorem intermediate_profile_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∃ T : Set (Reservoir W), Generic T ∧ ∃ μ : ProbabilityMeasure TablePoint,
      Cube.marginal μ Sum.inl = fair ∧ (∀ a, μ.map (tableAction a) = μ) ∧
      (∀ (C : Catalog) A X, X ∈ genericFamily T →
        Coupled (μ.val.map C.observe) (Paired C.tests A X)) ∧
      ∀ J, EndpointIdeal (realInner W) J →
        ∃ a, ∃ ha : a ∈ K, ∀ (L : Bool → V) (C : Catalog) (σ : ℕ → Words.Word),
          (∀ b, L b ∈ W) → (∀ b, Closed W L b) → (∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W,
            RelWitness L b A R → ReadIn e h G ha J C.tests b A R) →
          Function.Injective σ → (μ.val.map C.observe).real (event W L σ C.tests) ≤ 1 / 2 := by
  intro W
  have mo := models e h hc hg
  have count : W.Countable := ((site h e.height).names_countable hm).image _
  obtain ⟨T,ht,_⟩ := exists_generic count ⟨univ,univ_real mo.outer,infinite_univ⟩
  obtain ⟨μ,fairμ,inv,couple⟩ := family_law mo.outer (ht.free mo.outer)
  refine ⟨T,ht,μ,fairμ,inv,couple,?_⟩
  intro J hj
  have ideal := hj.enlarge (realInner.subset W) mo.reals_eq
  obtain ⟨a,ha,pin⟩ := intermediate_comparison e h hm hc hg hj
  refine ⟨a,ha,?_⟩
  intro L C σ wl cl read inj
  apply generic_half mo.outer count mo.choice ideal ht wl cl _ inj C.measurable_tests
    (fun A _ => couple C (σ '' A))
  intro b A ma R mr r
  obtain ⟨B,m,ab,ma',w,mw,fw,⟨s,rfl,ls⟩,bit⟩ := read b A ma R mr r
  obtain ⟨q,pq,_⟩ := pin B m ab w mw fw
  exact pq.supports m.zf ma' (bit q pq) ls

theorem profile_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∃ T : Set (Reservoir W), Generic T ∧ ∃ μ : ProbabilityMeasure TablePoint,
      Cube.marginal μ Sum.inl = fair ∧ (∀ a, μ.map (tableAction a) = μ) ∧
      (∀ (C : Catalog) A X, X ∈ genericFamily T →
        Coupled (μ.val.map C.observe) (Paired C.tests A X)) ∧
      ∀ J, EndpointIdeal (realInner W) J →
        ∃ a ∈ K, ∀ (L : Bool → V) (C : Catalog) (σ : ℕ → Words.Word),
          (∀ b, L b ∈ W) → (∀ b, Closed W L b) → StageReadings e h G a J L C.tests →
          Function.Injective σ → (μ.val.map C.observe).real (event W L σ C.tests) ≤ 1 / 2 := by
  obtain ⟨T,ht,μ,fairμ,inv,couple,r⟩ := intermediate_profile_bound e h hm hc hg
  refine ⟨T,ht,μ,fairμ,inv,couple,?_⟩
  intro J hj
  obtain ⟨a,ha,u⟩ := r J hj
  refine ⟨a,ha,?_⟩
  intro L C σ wl cl read
  apply u L C σ wl cl
  intro b A ma R mr he
  obtain ⟨d,hd,ad,rd⟩ := read b A ma R mr he
  exact ⟨_,stage_intermediate e h hg hd,stage_up e h hg ha hd ad,rd⟩

end Collapse

end Idempotent_Ultrafilters.Universe
