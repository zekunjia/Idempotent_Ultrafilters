module

public import Idempotent_Ultrafilters.MassLedgerSpaceLaw

/-! # Boolean readings under the joint stream law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Realization

variable {d : Model N} {z : Realization d} {s t : V} {A C : Set d.Sample}

theorem meaning (z : Realization d) (e : d.stage.Event s) :
    z.Meaning s {y | z.eval s y = true} := ⟨e,Eventually.of_forall fun _ => Iff.rfl⟩

theorem Meaning.event (u : z.Meaning s A) : d.stage.Event s := u.1

theorem Meaning.nullMeasurable (u : z.Meaning s A) : NullMeasurableSet A z.law.toMeasure :=
  ⟨_,Law.Cube.measurable (z.clopen_eval s),u.2⟩

theorem Meaning.volume_eq (u : z.Meaning s A) :
    z.law.toMeasure.real A = volume d.w s :=
  (measureReal_congr u.2).trans (z.volume_eq u.1)

theorem Meaning.congr (u : z.Meaning s A) (f : A =ᵐ[z.law.toMeasure] C) :
    z.Meaning s C := ⟨u.1,f.symm.trans u.2⟩

theorem Meaning.unique (u : z.Meaning s A) (v : z.Meaning s C) :
    A =ᵐ[z.law.toMeasure] C := u.2.trans v.2.symm

private theorem subset (z : Realization d) (a : IsClopen A) (c : IsClopen C)
    (eq : ∀ i, ∀ x ∈ d.stage.X, d.bits i x ∈ A → d.bits i x ∈ C) :
    A ≤ᵐ[z.law.toMeasure] C := by
  have dis (i) : ZFSet.sep (fun x => d.bits i x ∈ A \ C) d.stage.X = ∅ := by
    ext x
    rw [ZFSet.mem_sep,Set.mem_sdiff]
    exact iff_of_false (fun e => e.2.2 (eq i x e.1 e.2.1)) (ZFSet.notMem_empty _)
  apply ae_subset.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top z.law.toMeasure _)).mp
  apply tendsto_nhds_unique (z.reads _ (a.diff c))
  simp only [dis,d.charge.empty d.model]
  exact tendsto_const_nhds

/-- Any clopen test with the correct readings represents the event. -/
theorem meaning_of_read (z : Realization d) (e : d.stage.Event s) (a : IsClopen A)
    (eq : ∀ i, ∀ x ∈ d.stage.X, d.bits i x ∈ A ↔ x ∈ readAt s i) : z.Meaning s A := by
  have m (i) (x) (hx : x ∈ d.stage.X) := (eq i x hx).trans (z.eval_bits e i x).symm
  exact ⟨e,eventuallySubset_antisymm_iff.mpr
    ⟨z.subset a (z.clopen_eval _) (fun i x hx => (m i x hx).mp),
     z.subset (z.clopen_eval _) a (fun i x hx => (m i x hx).mpr)⟩⟩

theorem meaning_all (z : Realization d) : z.Meaning (constant d.stage.X) univ := by
  apply z.meaning_of_read (d.stage.constant_event d.stage.alg.univ) isClopen_univ
  intro i x hx
  rw [readAt_constant]
  exact iff_of_true (mem_univ _) hx

theorem meaning_empty (z : Realization d) : z.Meaning (constant ∅) ∅ := by
  have e := d.stage.alg.diff _ d.stage.alg.univ _ d.stage.alg.univ
  rw [show d.stage.X \ d.stage.X = ∅ by ext; simp] at e
  exact z.meaning_of_read (d.stage.constant_event e) isClopen_empty (by intro i x _; simp)

theorem Meaning.diff (u : z.Meaning s A) (v : z.Meaning t C) :
    z.Meaning (Mass.diff s t) (A \ C) := by
  refine (z.meaning_of_read (u.event.diff v.event)
    ((z.clopen_eval s).diff (z.clopen_eval t)) ?_).congr ?_
  · intro i x _
    simp only [Set.mem_sdiff,mem_ofPred_eq,z.eval_bits u.event,z.eval_bits v.event,
      readAt_diff,ZFSet.mem_sdiff]
  · filter_upwards [u.2,v.2] with y e f
    exact and_congr e.symm (not_congr f.symm)

theorem Meaning.join (u : z.Meaning s A) (v : z.Meaning t C) :
    z.Meaning (Mass.join s t) (A ∪ C) := by
  refine (z.meaning_of_read (u.event.join v.event)
    ((z.clopen_eval s).union (z.clopen_eval t)) ?_).congr ?_
  · intro i x _
    simp only [mem_union,mem_ofPred_eq,z.eval_bits u.event,z.eval_bits v.event,
      readAt_join,ZFSet.mem_union]
  · filter_upwards [u.2,v.2] with y e f
    exact or_congr e.symm f.symm

theorem Meaning.compl (h : z.Meaning s A) :
    z.Meaning (Mass.diff (constant d.stage.X) s) Aᶜ := by
  simpa only [compl_eq_univ_sdiff] using z.meaning_all.diff h

theorem Meaning.below (u : z.Meaning s A) (v : z.Meaning t C) (b : Below d.w s t) :
    A ≤ᵐ[z.law.toMeasure] C := by
  have a := u.diff v
  apply ae_subset.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top z.law.toMeasure _)).mp
  rw [a.volume_eq]
  apply tendsto_nhds_unique (a.event.2.tendsto d.model d.stage.alg d.charge)
  simp only [readAt_diff]
  exact b

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
