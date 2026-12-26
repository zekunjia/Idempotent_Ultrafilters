module

public import Idempotent_Ultrafilters.LawSingleFilter
public import Idempotent_Ultrafilters.LawSingleSound
public import Idempotent_Ultrafilters.CollapseMassClosure

/-! # A coded sample with all-label responses in each positive compact body -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words Collapse

set_option synthInstance.maxSize 512

variable {M D N : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {K : V} {G : Set (P K)}

theorem sample_filter {W : Set V} (d : System N W v R)
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (s : ℕ → Member d.B) (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (hx : X ∈ v) (mx : X ∈ reals N) {K' : Mixed.Family} (mk : family K' ∈ W)
    (pos : (d.law.toMeasure.map (sample numbers.toEmbedding s))
      (Dyadic.samples (Dyadic.weave numbers) K') ≠ 0)
    (eq : W = (site h e.height).ext G := by rfl) :
    ∃ H, d.stage.site.GroundGeneric H ∧ d.stage.site.labels H ∈ W ∧
      Intermediate e h G (d.stage.site.ext H) ∧
      ∃ z ∈ Dyadic.samples (Dyadic.weave numbers) K',
        Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W ∧
        (∀ i, z.1 (numbers.symm i) = true ↔ d.stage.Hit H (d.seed i)) ∧
        (∀ i, z.2 i = true ↔ d.stage.Hit H (d.answer (s i).val)) ∧
        range (d.filterRow H) = reals (d.stage.site.ext H) ∧
        (∃ w, family w ∈ d.stage.site.ext H ∧ Mixed.FreeOn (reals (d.stage.site.ext H)) w ∧
          ∀ a : Member d.B, d.filterRow H a ∈ w ↔ d.stage.Hit H (d.answer a.val)) ∧
        ∀ F : Finset (Member d.B), ∀ b : ℕ, ∃ m ∈ X, b ≤ m ∧
          ∀ a ∈ F, (m ∈ d.filterRow H a ↔ d.stage.Hit H (d.answer a.val)) := by
  subst W
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  obtain ⟨sb,sc⟩ := mass_size e h hc hg m d.choice d.universe_mem d.hered d.sub d.stage rfl
  have cover := mass_cover e h hc hg m d.choice d.stage.site.inside sc
  have sp := small_power_of_cover e h hc hg m d.stage.site.inside cover
  obtain ⟨H,gen,mh,z,mz,read⟩ := d.sample_filter_of_small (m.countable hm) hw dc
    (m.sub hg) sb sc sp numbers s ms hx (m.sub hg (mem_reals.mp mx)) mk pos
  obtain ⟨A,ma,f,hf,onto⟩ := cover
  exact ⟨H,gen,mh,m.extend_covered hc hg d.stage.site ma hf onto gen mh,z,mz,read⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
