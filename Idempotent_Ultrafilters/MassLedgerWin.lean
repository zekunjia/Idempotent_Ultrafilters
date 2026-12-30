module

public import Idempotent_Ultrafilters.MassLedgerWinCode
public import Idempotent_Ultrafilters.MassLedgerWinSets
public import Idempotent_Ultrafilters.MassLedgerWinFinite

/-! # A comparison ledger for the law read from an agreement table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set Demand MeasureTheory

variable {N : Set V} {d : Model N} (z : Realization d) (f : V → ℕ → V)

set_option synthInstance.maxSize 512

theorem win_meaning (b : d.Sample → Board N d.B)
    (he : ∀ (g : Member (masks N)) (t : Member d.B) (m : ℕ),
      z.Meaning (f (ZFSet.pair g.val t.val) m) {y | agrees t m (side g (b y))})
    {a : V} (h : Valid N (masks N) d.B a) (n : ℕ) :
    z.Meaning (winStream d f a n) (b ⁻¹' wins N d.B a n) := by
  rw [wins_eq]
  simp only [preimage_iUnion,preimage_iInter]
  have fin : {j : V | j ∈ tests a}.Finite := h.2.1
  have one (m : ℕ) (j : V) (hj : j ∈ tests a) :
      z.Represents (fun i x => x ∈ readAt (f j m) i) (b ⁻¹' boardEquation N d.B j m) := by
    obtain ⟨g,hg,t,ht,rfl⟩ := ZFSet.mem_prod.mp (h.2.2.1 hj)
    let u : Member (masks N) := ⟨g,hg⟩
    let v : Member d.B := ⟨t,ht⟩
    rw [show ZFSet.pair g t = ZFSet.pair u.val v.val from rfl,boardEquation_pair]
    exact (he u v m).represents
  have m := Realization.Represents.some (allowed_finite a n)
    (fun m _ => Realization.Represents.all fin (one m))
  unfold Realization.Represents at m
  convert m using 1
  apply congrArg omegaGraph
  funext i
  ext x
  simp only [ZFSet.mem_sep,allowed,mem_ofPred_eq]
  apply and_congr Iff.rfl
  exact ⟨fun ⟨m,mn,km,mu,e⟩ => ⟨m,⟨mn,km,mu⟩,e⟩,
    fun ⟨m,⟨mn,km,mu⟩,e⟩ => ⟨m,mn,km,mu,e⟩⟩

/-- The internal price uses the completed mass, so a limiting probability
exactly equal to the threshold is never counted as a strict win. -/
theorem comparisons (hf : Uniform N f) (b : d.Sample → Board N d.B) (hb : Measurable b)
    (he : ∀ (g : Member (masks N)) (t : Member d.B) (m : ℕ),
      z.Meaning (f (ZFSet.pair g.val t.val) m) {y | agrees t m (side g (b y))}) :
    ∃ Paid, Comparisons (z.law.map b) Paid := by
  refine ⟨affordable d f,fun {_ _ _} => affordable_def d f hf,?_⟩
  intro a h n
  have u := win_meaning z f b he h n
  have e : (z.law.map b).toMeasure.real (wins N d.B a n) =
      z.law.toMeasure.real (b ⁻¹' wins N d.B a n) := by
    rw [measureReal_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hb (Law.Cube.measurable (wins_clopen h n)),measureReal_def]
  change affordable d f a n ↔ _ < (z.law.map b).toMeasure.real _
  have s : Stream d.stage.C d.w (winStream d f a n) := u.event.2
  rw [affordable,e,u.volume_eq,s.mass_eq]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
