module

public import Idempotent_Ultrafilters.CompareReady

/-! # Comparison for two definable families with a common ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem Intermediate.compare_formula {e : InaccessibleCut M D K} {h : TransitiveZF M}
    (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ w, family w ∈ N → Mixed.FreeOn (reals N) w →
    ∀ x ∈ N, ∀ y ∈ N, ∀ φ ψ : Formula 2,
    ∀ X ∈ reals W, ∀ Y ∈ reals W,
    Pseudo w X → Pseudo w Y → φ.sat W (args x (real X)) → ψ.sat W (args y (real Y)) →
    ∃ P ∈ reals W, ∃ Q ∈ reals W, φ.sat W (args x (real P)) ∧
      ψ.sat W (args y (real Q)) ∧ (P ∩ Q).Infinite := by
  intro W w hw hf x hx y hy φ ψ X hX Y hY px py tx ty
  obtain ⟨b₀,hb₀,h₀⟩ := real_stage e h hc hg hX
  obtain ⟨b₁,hb₁,h₁⟩ := real_stage e h hc hg hY
  obtain ⟨c,hc',bc₀,bc₁⟩ := common_bound e hb₀ hb₁
  obtain ⟨b,hb,cb,I,i,S,F,⟨A,hA,small⟩,hF,eq⟩ := m.cofinal c hc'
  have hn := m.zf
  have fX : X ∈ reals (S.ext F) := by
    rw [show S.ext F = _ from eq]
    exact stage_up e h hg hb₀ hb (fun _ h => cb (bc₀ h)) h₀
  have fY : Y ∈ reals (S.ext F) := by
    rw [show S.ext F = _ from eq]
    exact stage_up e h hg hb₁ hb (fun _ h => cb (bc₁ h)) h₁
  have fL : S.labels F ∈ W := by
    have m := S.generic_mem hn hF.1
    rw [show S.ext F = _ from eq] at m
    exact trace_subset h e.height (h.transitive e.height hb) hg m
  obtain ⟨u,hu,p,pu,tu⟩ :=
    m.ready hm hc hg S hA small hF fL hw hf hx φ fX px tx
  obtain ⟨v,hv,q,qv,tv⟩ :=
    m.ready hm hc hg S hA small hF fL hw hf hy ψ fY py ty
  obtain ⟨a,ha,below⟩ := m.below
  obtain ⟨J,hJ,hpq,hp,hq⟩ := product_below e h hc hg ha hn below S hA small p q
  obtain ⟨P,hP,ep,pt⟩ := tu _ (S.prod_fst_generic S hn hJ) hp ⟨_,hpq,rfl⟩
  obtain ⟨Q,hQ,eq,qt⟩ := tv _ (S.prod_snd_ground S hn hJ) hq ⟨_,hpq,rfl⟩
  exact ⟨P,hP,Q,hQ,pt,qt,S.overlap hn hu hv
    (fun _ r _ s => px.inter (pu _ r) (qv _ s)) hJ hpq ep eq⟩

theorem compare_formula (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
    ∀ x ∈ B, ∀ y ∈ B, ∀ φ ψ : Formula 2,
    ∀ X ∈ reals W, ∀ Y ∈ reals W,
    Pseudo w X → Pseudo w Y → φ.sat W (args x (real X)) → ψ.sat W (args y (real Y)) →
    ∃ P ∈ reals W, ∃ Q ∈ reals W, φ.sat W (args x (real P)) ∧
      ψ.sat W (args y (real Q)) ∧ (P ∩ Q).Infinite :=
  (stage_intermediate e h hg ha).compare_formula hm hc hg

end Collapse

end Idempotent_Ultrafilters.Universe
