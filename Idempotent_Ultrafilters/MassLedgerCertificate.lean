module

public import Idempotent_Ultrafilters.MassLedgerBoard
public import Idempotent_Ultrafilters.MassLedgerReading
public import Idempotent_Ultrafilters.MassLedgerBounded

/-! # Decoding an ultrafilter from a single sample -/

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

variable {s : ℕ → Member (carrier h₀)} {C : Listing}

def Certified (W : Set V) (s : ℕ → Member (carrier h₀)) (T : Law.Tests) (z : Law.Sample) :=
  ∃ H : Set c.model.stage.P, c.model.stage.site.GroundGeneric H ∧
    (Rel.Profile.Tag.raw z ∈ reals W → c.model.stage.site.labels H ∈ W) ∧
    (∃ Z ∈ reals (c.model.stage.site.ext H), numbers ⁻¹' Z = support z.1) ∧
    range (Law.testSet T z) = reals (c.model.stage.site.ext H) ∧
    family (answerFamily T z) ∈ c.model.stage.site.ext H ∧
    Mixed.FreeOn (reals (c.model.stage.site.ext H)) (answerFamily T z) ∧
    (∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true) ∧
    (∀ i, z.2 i = true ↔ c.model.stage.Hit H (c.yes (s i).val)) ∧
    ∀ i m, T i z m = true ↔ c.model.stage.Hit H (c.row (s i).val m)

theorem certify (hm : N.Countable) (onto : Function.Surjective s)
    (e : ∀ i, C.term i = (indexing h₀).term (s i))
    {t : SampleNames c.model.stage.site} (tb : t.labels = carrier h₀) (full : t.Complete)
    (D : Sample.Board t) {H : Set c.model.stage.P} {z : Law.Sample}
    (gen : c.model.stage.site.GroundGeneric H)
    (labels : Rel.Profile.Tag.raw z ∈ reals W → c.model.stage.site.labels H ∈ W)
    (chart : (∀ i, i ∈ t.row H D.maskLabel ↔ c.model.stage.Hit H (c.model.atom (nat i))) ∧
        ∀ a : Member (carrier h₀),
          (SampleNames.Hit c.model.stage.site H t.yes a.val ↔ c.model.stage.Hit H (c.yes a.val)) ∧
          ∀ i, i ∈ t.row H a.val ↔ c.model.stage.Hit H (c.row a.val i))
    (a : ∀ i, i+i ∈ Rel.Profile.Tag.raw z ↔ i ∈ t.row H D.maskLabel)
    (b : ∀ i, i+i+1 ∈ Rel.Profile.Tag.raw z ↔ SampleNames.Hit c.model.stage.site H t.yes (s i).val)
    (ret : ∀ n, D.ReturnAt univ H n) :
    c.Certified W s C.tests z := by
  have seed (i : ℕ) : z.1 (numbers.symm i) = true ↔ i ∈ t.row H D.maskLabel := (Rel.Profile.Tag.even_bit z i).symm.trans (a i)
  have ans (i : ℕ) := (Rel.Profile.Tag.odd_bit z i).symm.trans (b i)
  have hits (i : ℕ) := (ans i).trans (chart.2 (s i)).1
  have rows := c.reading_on_filter hm e gen (fun i => (seed i).trans (chart.1 i)) hits
  have read (i : ℕ) : Law.testSet C.tests z i = t.row H (s i).val :=
    Set.ext fun j => (rows i j).trans ((chart.2 (s i)).2 j).symm
  obtain ⟨cov,w,mw,free,answer⟩ := D.ultrafilter h₀ gen full ret
  have es (i : ℕ) : (s i).val ∈ t.labels := tb.symm ▸ (s i).property
  have cover : range (Law.testSet C.tests z) = reals (c.model.stage.site.ext H) := by
    ext A
    rw [cov]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,es i,(read i).symm⟩
    rintro ⟨x,mx,rfl⟩
    obtain ⟨i,eq⟩ := onto ⟨x,tb ▸ mx⟩
    exact ⟨i,by rw [read,eq]⟩
  have bit (i : ℕ) : Law.testSet C.tests z i ∈ w ↔ z.2 i = true := by
    rw [read,answer _ (es i),ans]
  have eq : answerFamily C.tests z = w := by
    ext A
    constructor
    · rintro ⟨i,rfl,h⟩
      exact (bit i).mpr h
    intro h
    obtain ⟨i,rfl⟩ := cover.symm.subset (free.subset h)
    exact ⟨i,rfl,(bit i).mp h⟩
  refine ⟨H,gen,labels,⟨_,t.row_mem h₀ gen D.mask_mem,?_⟩,cover,eq.symm ▸ mw,
    eq.symm ▸ free,by rw [eq]; exact bit,hits,rows⟩
  ext i
  change numbers i ∈ t.row H D.maskLabel ↔ z.1 i = true
  rw [← seed,Equiv.symm_apply_apply]

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
