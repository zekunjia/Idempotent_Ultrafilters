module

public import Idempotent_Ultrafilters.MassLedgerCertificate

/-! # One coded region for all ambient samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

namespace Chart

variable (c : Chart h₀ hc₀ ν)

open Indexing

theorem region (hm : N.Countable) (hw : TransitiveZF W) (dc : DependentChoice W)
    (sub : N ⊆ W) (sc : SmallSet W c.model.stage.site.carrier)
    (sp : SmallSet W (internalPower N c.model.stage.site.carrier))
    (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    {s : ℕ → Member (carrier h₀)} {C : Listing}
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (e : ∀ i, C.term i = (indexing h₀).term (s i)) :
    ∃ u ∈ reals W, (marginal h₀ ν s).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, c.Certified W s C.tests z := by
  obtain ⟨t,tb,full,z,mz,chart⟩ := c.charts hm
  have es (i : ℕ) : (s i).val ∈ t.labels := tb.symm ▸ (s i).property
  have all (a) (ma : a ∈ t.labels) : ∃ i, (s i).val = a := by
    obtain ⟨i,e⟩ := onto ⟨a,tb ▸ ma⟩
    exact ⟨i,congrArg Subtype.val e⟩
  obtain ⟨D,idx,eq,_,_⟩ := Sample.Board.of_small h₀ hw dc sub c.model.stage.site sc
    (fun _ => mem_internalPower) sp t mz h₀.empty ms es all
  have read := c.board hm r hu s tb D (by rw [eq]; exact chart)
  obtain ⟨g,mg,sel⟩ := c.selector_hits hw sub ms onto hm r hu idx.1
  let T := c.model.stage.site.rebase h₀ hw sub
  obtain ⟨u,mu,ok⟩ := D.check_code T h₀ hw sub idx ms mg
  refine ⟨u,mu,?_,?_⟩
  · rw [← c.map_project]
    apply (mem_ae_iff_prob_eq_one (Sample.region_gdelta u).measurableSet).mp
    apply (ae_map_iff ((project_measurable h₀).comp c.z.raw_measurable).aemeasurable
      (Sample.region_gdelta u).measurableSet).mpr
    filter_upwards [read,sel] with y good selected
    obtain ⟨gen,seed,ans,ret⟩ := good
    apply (ok _).mpr
    apply D.checked_of_generic h₀ hw sub es gen selected _ _ ret
    · intro i
      rw [Rel.Profile.Tag.even_bit]
      exact seed i
    intro i
    rw [Rel.Profile.Tag.odd_bit]
    exact ans i
  intro x hx
  obtain ⟨gen,a,b,ret⟩ := D.generic_of_checked h₀ hw sub es ((ok _).mp hx)
  exact c.certify hm onto e tb full D gen (fun mx => D.decoded_labels h₀ hw sub idx mg mx)
    (by rw [eq]; exact chart _) a b ret

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
