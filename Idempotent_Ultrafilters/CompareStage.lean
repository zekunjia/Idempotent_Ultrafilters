module

public import Idempotent_Ultrafilters.ComparePinned
public import Idempotent_Ultrafilters.CollapseModels

/-! # Canonical readings of an endpoint ideal in every sufficiently late stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem Intermediate.pinned_stage {e : InaccessibleCut M D K} {h : TransitiveZF M}
    (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ J, EndpointIdeal W J → ∀ x ∈ N, ∀ φ : Formula 2,
    (∀ z ∈ W, z ∈ family J ↔ φ.sat W (args x z)) →
    ∀ w, family w ∈ N → Mixed.FreeOn (reals N) w → ∃ q, Pinned W N J w q := by
  intro W J hj x hx φ he w hw hf
  let S := site h e.height
  have mo := models e h hc hg
  have ww : W.Countable := (S.names_countable hm).image _
  have hb := m.zf
  have sub := m.sub hg
  obtain ⟨y,hy,ψ,hψ⟩ := reader_formula mo.outer hb sub hx φ he hw
  let q := {A ∈ reals N | ψ.sat W (args y (real A))}
  have hq : family q ∈ N := m.formula_trace hm hc hg hy ψ
  obtain ⟨a,ha,below⟩ := m.below
  refine ⟨q,pin hb mo.outer sub ww (mo.choice.dependentChoice mo.outer) hj hf
    (pseudo_below e h hc hg ha hb below w hw hf) hq (fun _ a => a.1) ?_⟩
  intro A hA X hX px
  constructor
  · intro ax
    obtain ⟨Y,hY,py,cy⟩ := (hψ _ hA).mpr ax.2
    exact m.stable_sign hm hc hg J hj x hx φ he w hw hf A hA Y hY py cy X hX px
  · intro cy
    exact ⟨hA,(hψ _ hA).mp ⟨X,hX,px,cy⟩⟩

theorem pinned_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ J, EndpointIdeal W J → ∀ x ∈ B, ∀ φ : Formula 2,
    (∀ z ∈ W, z ∈ family J ↔ φ.sat W (args x z)) →
    ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w → ∃ q, Pinned W B J w q :=
  (stage_intermediate e h hg ha).pinned_stage hm hc hg

theorem late_definition (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal (realInner ((site h e.height).ext G)) J) :
    let W := (site h e.height).ext G
    ∃ a, ∃ ha : a ∈ K, ∃ x ∈ (site h (h.transitive e.height ha)).ext (trace a G),
      ∃ φ : Formula 2, ∀ z ∈ W, z ∈ family J ↔ φ.sat W (args x z) := by
  intro W
  have mo := models e h hc hg
  have d := (top W (seedParams W) 0).mem (hull_expr (inner_hull hj.internal))
  obtain ⟨x,hx,φ,he⟩ := pack_named mo.outer seedParams.empty seedParams.pair d
  obtain ⟨a,ha,hxa⟩ := parameter_stage e h hc hg hx
  exact ⟨a,ha,x,hxa,φ,he⟩

theorem intermediate_comparison (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal (realInner ((site h e.height).ext G)) J) :
    let W := (site h e.height).ext G
    ∃ a, ∃ ha : a ∈ K, ∀ B, Intermediate e h G B →
      (site h (h.transitive e.height ha)).ext (trace a G) ⊆ B →
      ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w → ∃! q, Pinned W B J w q := by
  intro W
  have mo := models e h hc hg
  have hJ := hj.enlarge (realInner.subset W) mo.reals_eq
  obtain ⟨a,ha,x,hxa,φ,he⟩ := late_definition e h hc hg hj
  refine ⟨a,ha,?_⟩
  intro B m ab w hw hf
  obtain ⟨q,hq⟩ := m.pinned_stage hm hc hg J hJ x (ab hxa) φ he
    w hw hf
  obtain ⟨_,hb,below⟩ := m.below
  obtain ⟨X,hX,px⟩ := pseudo_below e h hc hg hb m.zf below w hw hf
  refine ⟨q,hq,?_⟩
  intro r hr
  ext A
  exact ⟨fun ar => (hq.decides A (hr.free.subset ar) X hX px).mpr
    ((hr.decides A (hr.free.subset ar) X hX px).mp ar),
    fun aq => (hr.decides A (hq.free.subset aq) X hX px).mpr
    ((hq.decides A (hq.free.subset aq) X hX px).mp aq)⟩

theorem comparison (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal (realInner ((site h e.height).ext G)) J) :
    let W := (site h e.height).ext G
    ∃ a ∈ K, ∀ b, ∀ hb : b ∈ K, a ⊆ b →
      let B := (site h (h.transitive e.height hb)).ext (trace b G)
      ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w → ∃! q, Pinned W B J w q := by
  obtain ⟨a,ha,r⟩ := intermediate_comparison e h hm hc hg hj
  exact ⟨a,ha,fun _ hb ab =>
    r _ (stage_intermediate e h hg hb) (stage_up e h hg ha hb ab)⟩

end Collapse

end Idempotent_Ultrafilters.Universe
