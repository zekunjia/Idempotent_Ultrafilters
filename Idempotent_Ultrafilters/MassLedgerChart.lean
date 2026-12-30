module

public import Idempotent_Ultrafilters.MassLedgerAssembly
public import Idempotent_Ultrafilters.MassLedgerProjection
public import Idempotent_Ultrafilters.MassLedgerRetract
public import Idempotent_Ultrafilters.MassLedgerRegistryIndex

/-! # The measure space seen by the unshifted term answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

noncomputable abbrev base (h : TransitiveZF N) (hc : InternalChoice N)
    {w : V → ℝ} (hw : Charge N (world N (carrier h)) w) : Model N :=
  ⟨h,hc,carrier h,mem h,w,hw⟩

structure Chart (h : TransitiveZF N) (hc : InternalChoice N)
    (ν : ProbabilityMeasure (Signals N (carrier h))) where
  w : V → ℝ
  charge : Charge N (world N (carrier h)) w
  z : Realization (base h hc charge)
  projected : z.law.map z.raw = ν.map (flatten h)
  coherent : (indexing h).Coherent ν
  complete : ∀ s, (base h hc charge).stage.Event s → z.Express {y | z.eval s y = true}

namespace Chart

variable (c : Chart h₀ hc₀ ν)

noncomputable abbrev model := base h₀ hc₀ c.charge
noncomputable abbrev row (a : V) (i : ℕ) := c.model.test (circuit h₀) (ZFSet.pair ∅ a) i
noncomputable abbrev yes (a : V) := c.model.atom (ZFSet.pair ∅ a)

theorem row_term {k} {a : Env k → V} {i : Env k → ℕ} (ha : Term N a) (hi : Number N i) :
    Term N fun u => c.row (a u) (i u) := by
  let q := circuit h₀
  simp only [row,Model.test,leftPart_pair,rightPart_pair]
  exact c.model.output_term (Term.param h₀.empty) (q.input_term ha) (q.prog_term ha)
    (q.out_term ha hi)

theorem row_meaning (t : Member (carrier h₀)) (i : ℕ) :
    c.z.Meaning (c.row t.val i)
      {y | (circuit h₀).test (origin h₀) t i (c.z.raw y) = true} :=
  c.z.at_test (circuit h₀) (origin h₀) t i

theorem answer_meaning (t : Member (carrier h₀)) :
    c.z.Meaning (c.yes t.val) {y | c.z.raw y (.inr (origin h₀,t)) = true} :=
  c.z.meaning (c.model.bit_event (pair_coords (empty_mask h₀) t.property))

theorem coherent_answers (hm : N.Countable) :
    ∀ᵐ y ∂c.z.law.toMeasure, ∀ t u : Member (carrier h₀),
      (indexing h₀).term t = (indexing h₀).term u →
        c.z.raw y (.inr (origin h₀,t)) = c.z.raw y (.inr (origin h₀,u)) := by
  let _ := countable_member h₀ hm (mem h₀)
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro u
  by_cases e : (indexing h₀).term t = (indexing h₀).term u
  · have m : MeasurableSet {y : Signals N (carrier h₀) |
        y (.inr (origin h₀,t)) = y (.inr (origin h₀,u))} :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
    have a : ∀ᵐ y ∂(c.z.law.map c.z.raw).toMeasure,
        y (.inr (origin h₀,t)) = y (.inr (origin h₀,u)) := by
      rw [c.projected]
      apply (ae_map_iff (flatten_measurable h₀).aemeasurable m).mpr
      exact c.coherent.mono fun _ b => b _ _ _ e
    exact (ae_of_ae_map c.z.raw_measurable.aemeasurable a).mono fun _ p _ => p
  exact Eventually.of_forall fun _ b => (e b).elim

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
