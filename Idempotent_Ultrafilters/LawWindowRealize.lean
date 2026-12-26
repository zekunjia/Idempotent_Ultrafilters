module

public import Idempotent_Ultrafilters.LawWindowRealizeBits
import Mathlib.Topology.Metrizable.Urysohn

/-! # External probability laws realizing the internal clopen weights of a charge -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Charge

open MeasureTheory Set Filter ForcingName
open scoped Classical ENNReal Topology

variable {M : Set V} {X : V} {w : V → ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Split the internal mass at each requested predicate. The resulting finite
measure is supported on the image of the current piece. -/
private theorem partition [MeasurableSingletonClass Ω]
    (hw : Charge M X w) (h : TransitiveZF M) (f : V → Ω)
    (F : Finset (Set Ω)) (ok : ∀ A ∈ F, ZFSet.sep (fun x => f x ∈ A) X ∈ M)
    (Y : V) (my : Y ∈ M) (sub : Y ⊆ X) :
    ∃ μ : Measure Ω, μ univ = ENNReal.ofReal (w Y) ∧
      (∀ S : Set Ω, (∀ y ∈ Y, f y ∉ S) → μ S = 0) ∧
      ∀ A ∈ F, μ A = ENNReal.ofReal (w (Y ∩ ZFSet.sep (fun x => f x ∈ A) X)) := by
  induction F using Finset.induction_on generalizing Y with
  | empty =>
    by_cases ne : ∃ y, y ∈ Y
    · obtain ⟨y,hy⟩ := ne
      refine ⟨ENNReal.ofReal (w Y) • Measure.dirac (f y),by simp,?_,by simp⟩
      exact fun S e => by simp [Measure.dirac_apply,e y hy]
    · have eq : Y = ∅ := by
        ext y
        simpa using show y ∉ Y from fun hy => ne ⟨_,hy⟩
      exact ⟨0,by simp [eq,hw.empty h],by simp,by simp⟩
  | @insert A F _ ih =>
    let Z := ZFSet.sep (fun x => f x ∈ A) X
    have mz : Z ∈ M := ok _ (Finset.mem_insert_self _ _)
    have small : ∀ S ∈ F, ZFSet.sep (fun x => f x ∈ S) X ∈ M :=
      fun S hs => ok S (Finset.mem_insert_of_mem hs)
    obtain ⟨μ,mμ,sμ,eμ⟩ := ih small (Y ∩ Z) (internal_inter h my mz)
      (fun _ hy => sub (ZFSet.mem_inter.mp hy).1)
    obtain ⟨ν,mν,sν,eν⟩ := ih small (Y \ Z) (internal_diff h my mz)
      (fun _ hy => sub (ZFSet.mem_sdiff.mp hy).1)
    have split {B : V} (mb : B ∈ M) :
        ENNReal.ofReal (w B) =
          ENNReal.ofReal (w (B ∩ Z)) + ENNReal.ofReal (w (B \ Z)) := by
      rw [hw.split h mb mz,ENNReal.ofReal_add
        (hw.bounded _ (internal_inter h mb mz)).1 (hw.bounded _ (internal_diff h mb mz)).1]
    refine ⟨μ + ν,?_,?_,?_⟩
    · rw [add_apply,mμ,mν,← split my]
    · intro S e
      rw [add_apply,sμ _ (fun _ hy => e _ (ZFSet.mem_inter.mp hy).1),
        sν _ (fun _ hy => e _ (ZFSet.mem_sdiff.mp hy).1),zero_add]
    intro B hB
    rw [add_apply]
    rcases Finset.mem_insert.mp hB with rfl|bm
    · have y : μ Bᶜ = 0 := sμ _ (fun _ hy h => h (ZFSet.mem_sep.mp (ZFSet.mem_inter.mp hy).2).2)
      have n : ν B = 0 := by
        apply sν
        intro x hx xb
        have hy := ZFSet.mem_sdiff.mp hx
        exact hy.2 (ZFSet.mem_sep.mpr ⟨sub hy.1,xb⟩)
      rw [measure_of_measure_compl_eq_zero y,mμ,n,add_zero]
    · let U := ZFSet.sep (fun x => f x ∈ B) X
      have l : Y ∩ Z ∩ U = Y ∩ U ∩ Z := by
        ext; simp only [ZFSet.mem_inter]; tauto
      have r : (Y \ Z) ∩ U = (Y ∩ U) \ Z := by
        ext; simp only [ZFSet.mem_inter,ZFSet.mem_sdiff]; tauto
      rw [eμ _ bm,eν _ bm]
      change ENNReal.ofReal (w (Y ∩ Z ∩ U)) + ENNReal.ofReal (w ((Y \ Z) ∩ U)) = _
      rw [l,r]
      exact (split (internal_inter h my (small _ bm))).symm

variable [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [SecondCountableTopology Ω] [BorelSpace Ω]

/-- Realize simultaneously the weights of every clopen set with an internal
preimage. Neither the map f nor the family of selected clopens has to be
coded in the transitive domain. -/
theorem realize (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M) (f : V → Ω) :
    ∃ π : ProbabilityMeasure Ω, ∀ A : Set Ω, IsClopen A →
      ZFSet.sep (fun x => f x ∈ A) X ∈ M →
      π.val.real A = w (ZFSet.sep (fun x => f x ∈ A) X) := by
  let I := {A : Set Ω // IsClopen A ∧ ZFSet.sep (fun x => f x ∈ A) X ∈ M}
  have approx (F : Finset I) : ∃ μ : ProbabilityMeasure Ω,
      ∀ A ∈ F, μ.toMeasure A.val = ENNReal.ofReal (w (ZFSet.sep (fun x => f x ∈ A.val) X)) := by
    have ok : ∀ A ∈ F.image Subtype.val, ZFSet.sep (fun x => f x ∈ A) X ∈ M := by
      intro A hA
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hA
      exact b.property.2
    obtain ⟨μ,mμ,_,eμ⟩ := hw.partition h f (F.image Subtype.val) ok X mx (fun _ a => a)
    refine ⟨⟨μ,⟨by rw [mμ,hw.total,ENNReal.ofReal_one]⟩⟩,fun A hA => ?_⟩
    change μ A.val = _
    rw [eμ _ (Finset.mem_image_of_mem _ hA),
      ZFSet.inter_eq_right_of_subset (fun _ e => (ZFSet.mem_sep.mp e).1)]
  choose P hp using approx
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  obtain ⟨π,_,hπ⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map P) univ_mem
  have hl : Tendsto P U (𝓝 π) := hπ
  refine ⟨π,fun A ha ma => ?_⟩
  have h0 : π.toMeasure (frontier A) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp ha,measure_empty]
  let _ : MetricSpace Ω := TopologicalSpace.metrizableSpaceMetric Ω
  have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl h0
  let a : I := ⟨A,ha,ma⟩
  have e : π.toMeasure A = ENNReal.ofReal (w (ZFSet.sep (fun x => f x ∈ A) X)) := by
    apply tendsto_nhds_unique t
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_ge_atTop ({a} : Finset I)).filter_mono (Ultrafilter.of_le _)]
      with F hF
    exact (hp F a (hF (Finset.mem_singleton_self a))).symm
  change π.toMeasure.real A = _
  rw [measureReal_def,e,ENNReal.toReal_ofReal (hw.bounded _ ma).1]

end Idempotent_Ultrafilters.Universe.Mass.Charge
