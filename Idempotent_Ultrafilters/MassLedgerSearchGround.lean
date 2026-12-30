module

public import Idempotent_Ultrafilters.MassLedgerSearchBook
public import Idempotent_Ultrafilters.MassSeedReturn

/-! # One increasing system of finite requests over each large set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory

open Demand Track OrbitSearch

variable {M : Set V} {B P g : V} {μ : ProbabilityMeasure (Board M B)} {v : Mixed.Family}
  {Y : Set ℕ} {t : ℕ → V}

/-- Each request may have its own exceptional null set. -/
def Recurrent (μ : ProbabilityMeasure (Board M B)) (v : Mixed.Family) :=
  ∀ U ∈ v, ∀ F : Finset (Member (masks M) × Member B),
    ∀ᵐ b ∂μ.toMeasure, {i ∈ U | ∀ q ∈ F, agrees q.2 i (side q.1 b)}.Infinite

theorem large (recur : Recurrent μ v) (hy : Y ∈ v) {E : V} (fin : FiniteV E) (g : V) (k : ℕ) :
    ∃ n, frac k k < μ.val.real (wins M B (code g E (real Y) k) n) := by
  classical
  let f (p : Member (masks M) × Member B) := ZFSet.pair p.1.val p.2.val
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp eq
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  have panel := (show {x | x ∈ E}.Finite from fin).preimage inj.injOn
  rw [frac_diag]
  obtain ⟨n,big⟩ := boardWindow_large (recur Y hy panel.toFinset) k
    (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  refine ⟨n,big.trans_le (measureReal_mono ?_)⟩
  rintro b ⟨i,hi,ki,iy,d⟩
  simp only [wins,start,base,tests,Demand.code,leftPart_pair,rightPart_pair,num_nat,mem_real,
    mem_ofPred_eq]
  exact ⟨i,hi,ki,iy,fun g t hgt => d (g,t) (panel.mem_toFinset.mpr hgt)⟩

theorem one_window (h : TransitiveZF M) (mb : B ∈ M) (recur : Recurrent μ v)
    (d : Book μ P) (hy : Y ∈ v) (my : Y ∈ reals M)
    (hg : g ∈ masks M) (ht : ∀ i, leftPart (t i) ∈ B) (k : ℕ) :
    ∃ n, ∃ b ∈ P, Fits Y t g b k n := by
  classical
  let F := (Finset.range k).image (firsts t)
  have hf : ∀ a ∈ F, a ∈ B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact ht i
  obtain ⟨E,fin,inc,both⟩ := double_labels h mb hg F hf
  obtain ⟨n,e⟩ := large recur hy fin g k
  have mu := mem_masks.mpr ⟨mem_reals.mp my,real_subset_omega Y⟩
  refine ⟨n,_,d.complete _ hg E fin inc _ mu k n e,?_⟩
  simp only [Fits,Covers,tests,base,start,Demand.code,leftPart_pair,rightPart_pair,num_nat,mem_real,
    true_and,iff_self,implies_true,and_true]
  exact fun j hj => both _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)

theorem ground (h : TransitiveZF M) (mb : B ∈ M) (recur : Recurrent μ v)
    (d : Book μ P) (hy : Y ∈ v) (my : Y ∈ reals M) (mt : omegaGraph t ∈ M)
    (ht : ∀ i, leftPart (t i) ∈ B) : ∃ u, ∀ n, check (masks M) P n Y t u := by
  let G := markers (seconds t)
  have mg : real G ∈ masks M :=
    mem_masks.mpr ⟨markers_mem h (seconds_mem h mt),real_subset_omega G⟩
  choose u e using one_window h mb recur d hy my mg ht
  exact ⟨u,all_checks.mpr fun _ => ⟨_,mg,fun _ _ => mem_real,fun k _ => e k⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
