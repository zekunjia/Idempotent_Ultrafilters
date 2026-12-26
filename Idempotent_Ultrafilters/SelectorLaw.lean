module

public import Idempotent_Ultrafilters.ReservoirLaw

/-!
# A compact bound using only reservoirs in a single selective ultrafilter

The ultrafilter meets the array requirements before the test catalog
or the probability law is chosen. Selective transfer then applies to
the closed witnesses for a positive-mass pair of compact cores.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

open MeasureTheory Set Filter Words
open Selective (Bits IsSelective supp)
open scoped symmDiff Classical

theorem Words.Total.meeting {R : Family} (ht : Total R) {r : Bases.OrderRel}
    (ho : Bases.Short r) : ∃ p : Ultrafilter ℕ, IsSelective p ∧ Meets R p := by
  obtain ⟨i,hi⟩ := exists_injective_nat Word
  let P (S : Set ℕ) : Set (Set ℕ) := {Y |
    Y ⊆ (base S)ᶜ ∨ Y ∈ Front R (base S) (menu i S 1) (menu i S 2) (menu i S 3)}
  have dense (A X : Set ℕ) (hx : X.Infinite) : ∃ Y ∈ P A, Y.Infinite ∧ Y ⊆ X := by
    rcases two_way (A := base A) hx with h|h
    · obtain ⟨Y,hf,hy,he⟩ :=
        ht.dense (menu i A 1) (menu i A 2) (menu i A 3) h inter_subset_right
      exact ⟨Y,.inr hf,hy,he.trans inter_subset_left⟩
    · exact ⟨_,.inl inter_subset_right,h,inter_subset_left⟩
  obtain ⟨p,hp,_,hm⟩ := Selective.meet_dense ho P dense univ infinite_univ
  refine ⟨p,hp,?_⟩
  intro X hx A B C
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := menu_onto hi X A B C
  obtain ⟨Y,hy,hY⟩ := hm S
  exact ⟨Y,hy,hY.resolve_left (disallow_complement hx hy)⟩

theorem Words.AnalyticMask.pick {Γ : Mask → Set ℕ → Prop} (ha : AnalyticMask Γ)
    {p : Ultrafilter ℕ} (hp : IsSelective p) (A : Mask)
    (hd : ∀ X ∈ p, ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧ Γ A Y) :
    ∃ Y ∈ p, Γ A Y := by
  obtain ⟨C,hC,h⟩ := ha
  let D := Prod.mk (bits A) ⁻¹' C
  have he (x : Bits) : Γ A (supp x) ↔ ∃ y, (x,y) ∈ D := by
    simpa only [D,mem_preimage,support_bits] using h (bits A) x
  by_contra hn
  have ht (x y) (hm : (x,y) ∈ D) : supp x ∉ p :=
    fun hx => hn ⟨supp x,hx,(he x).mpr ⟨y,hm⟩⟩
  obtain ⟨X,hx,hX⟩ := hp.transfer (hC.preimage (continuous_const.prodMk continuous_id)) ht
  obtain ⟨Y,hs,hi,hg⟩ := hd X hx
  have e : supp (bits Y) = Y := support_bits _
  rw [← e] at hs hi hg
  obtain ⟨y,hy⟩ := (he _).mp hg
  exact hi (hX _ y hy hs)

namespace Law

variable {R : Family} {p : Ultrafilter ℕ} {C : Catalog} {ν : Measure Sample}

theorem pair_any {K : Bool → Set Sample} {A : Mask} {Y : Set ℕ} :
    PairRule Prod.fst (Realizes C.tests) (fun _ => K false ∪ K true) A true Y →
    ∃ b, PairRule Prod.fst (Realizes C.tests) K A b Y := by
  rintro ⟨_,_,_,s,hs,t,ht,ha,h1,h2⟩
  have aux (x : Sample) (hx : x ∈ K false ∪ K true) : ∃ b, x ∈ K b :=
    hx.elim (fun h => ⟨false,h⟩) fun h => ⟨true,h⟩
  obtain ⟨i,hsi⟩ := aux s hs
  obtain ⟨j,htj⟩ := aux t ht
  exact ⟨_,i,j,rfl,s,hsi,t,htj,ha,h1,h2⟩

theorem selective_half (hp : IsSelective p) (hm : Meets R p) (ht : Total R)
    (hc : Coherent R) (hg : ∀ A X, X ∈ p → Coupled ν (Paired C.tests A X))
    {K : Bool → Set Sample}
    (hk : ∀ b, IsCompact (K b) ∧ K b ⊆ Favored R Prod.fst (Realizes C.tests) b) :
    ν.real (K false ∪ K true) ≤ 1 / 2 := by
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric Sample
  by_contra! hl
  let U := K false ∪ K true
  have hU : IsCompact U := (hk false).1.union (hk true).1
  have ha := pair_analytic (K := fun _ => U) continuous_fst C.measurable_realizes (fun _ => hU)
  apply no_analytic_readout hp hc hm (Γ := PairRule Prod.fst (Realizes C.tests) K)
    (fun _ _ _ => pair_sound ht hc (fun b => (hk b).2)) _
    (pair_analytic continuous_fst C.measurable_realizes (fun b => (hk b).1))
  intro A
  have dense : ∀ X ∈ p, ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧
      PairRule Prod.fst (Realizes C.tests) (fun _ => U) A true Y := by
    intro X hx
    obtain ⟨s,hs,t,ht',e,Y,hy,hyi,h1,h2⟩ :=
      (coupled_joint A X (hg A X hx)).same_set hU.measurableSet hl
    exact ⟨Y,hy,hyi,false,true,rfl,s,hs,t,ht',e,h1,h2⟩
  obtain ⟨Y,hy,hg'⟩ := ha.pick hp A dense
  obtain ⟨b,hb⟩ := pair_any (K := K) (C := C) hg'
  exact ⟨b,Y,hy,hb⟩

/-- A single law is chosen before any countable catalog. The conclusion
bounds inner mass and needs no measurability of either decision class. -/
theorem universal_half {r : Bases.OrderRel} (ho : Bases.Short r)
    (ht : Total R) (hc : Coherent R) :
    ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
      (∀ a, μ.map (tableAction a) = μ) ∧
      ∀ D : Catalog, (∀ K : Bool → Set Sample,
        (∀ b, IsCompact (K b) ∧ K b ⊆ Favored R Prod.fst (Realizes D.tests) b) →
        (μ.val.map D.observe).real (K false ∪ K true) ≤ 1 / 2) ∧
        Coupled (μ.val.map D.observe) (Paired D.tests ∅ univ) := by
  obtain ⟨p,hp,hm⟩ := ht.meeting ho
  have large (X : Set ℕ) (hx : X ∈ p) : X.Infinite := by
    intro hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    obtain ⟨k,hk,hg⟩ := Ultrafilter.nonempty_of_mem (inter_mem hx (hp.1.tail (m+1)))
    exact Nat.not_succ_le_self m (hg.trans (hm hk))
  obtain ⟨μ,hf,hi,hr⟩ := table_law (v := p) large
  refine ⟨μ,hf,hi,fun D => ?_⟩
  have h := D.paired_of_recurs tableAction_measurable hi hr
  exact ⟨fun _ => selective_half hp hm ht hc h,h ∅ univ univ_mem⟩

/-- No countable test catalog makes the names almost surely readable
with both decision classes measurable for this invariant law. -/
theorem simultaneous_exclusion {r : Bases.OrderRel} (ho : Bases.Short r)
    (ht : Total R) (hc : Coherent R) :
    ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
      (∀ a, μ.map (tableAction a) = μ) ∧
      ∀ D : Catalog, let ν := μ.val.map D.observe
      (∀ b, NullMeasurableSet (Favored R Prod.fst (Realizes D.tests) b) ν) →
        ¬ ∀ᵐ s ∂ν, Readable R D.tests s := by
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric Sample
  obtain ⟨μ,hf,hi,hμ⟩ := universal_half ho ht hc
  refine ⟨μ,hf,hi,fun D hn he => ?_⟩
  obtain ⟨hk,hp⟩ := hμ D
  have : IsProbabilityMeasure (μ.val.map D.observe) := (μ.map D.observe).property
  exact not_conull hn (favored_disjoint ht (fun _ _ h => h.1)) hk (ae_favored ht hc he hp)

end Law

end Idempotent_Ultrafilters
