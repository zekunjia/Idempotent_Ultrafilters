module

public import Idempotent_Ultrafilters.MassBoundCoded
public import Idempotent_Ultrafilters.MassRealizePairs
public import Idempotent_Ultrafilters.LawExtraTransport

/-! # One increasing system of finite requests over each large set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open Demand Track OrbitSearch

variable {M : Set V} {H B P g : V} {w : V → ℝ} {v : Mixed.Family}
  {Y : Set ℕ} {t : ℕ → V}

theorem one_window (h : TransitiveZF M) (mb : B ∈ M) (good : Good M H (family v) B w)
    (d : Book M H B w P) (hy : Y ∈ v) (my : Y ∈ reals M)
    (hg : g ∈ masks M) (ht : ∀ i, leftPart (t i) ∈ B) (k : ℕ) :
    ∃ n, ∃ b ∈ P, Fits Y t g b k n := by
  classical
  let F := (Finset.range k).image (firsts t)
  have hf : ∀ a ∈ F, a ∈ B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact ht i
  obtain ⟨E,fin,inc,both⟩ := double_labels h mb hg F hf
  obtain ⟨n,ok⟩ := exhausts_iff.mp (good.2.2 E fin inc _ (mem_family.mpr hy) k) k
  have e : Paid M H w (code g E (real Y) k) n := by
    simpa only [Paid,window,tests,base,start,Demand.code,leftPart_pair,rightPart_pair,num_nat] using ok
  have mu := mem_masks.mpr ⟨mem_reals.mp my,real_subset_omega Y⟩
  refine ⟨n,_,d.complete _ hg E fin inc _ mu k n e,?_⟩
  simp only [Fits,Covers,tests,base,start,Demand.code,leftPart_pair,rightPart_pair,num_nat,mem_real,
    true_and,iff_self,implies_true,and_true]
  exact fun j hj => both _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)

theorem ground (h : TransitiveZF M) (mb : B ∈ M) (good : Good M H (family v) B w)
    (d : Book M H B w P) (hy : Y ∈ v) (my : Y ∈ reals M) (mt : omegaGraph t ∈ M)
    (ht : ∀ i, leftPart (t i) ∈ B) : ∃ u, ∀ n, check (masks M) P n Y t u := by
  let G := markers (seconds t)
  have mg : real G ∈ masks M :=
    mem_masks.mpr ⟨markers_mem h (seconds_mem h mt),real_subset_omega G⟩
  choose u e using one_window h mb good d hy my mg ht
  exact ⟨u,all_checks.mpr fun _ => ⟨_,mg,fun _ _ => mem_real,fun k _ => e k⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
