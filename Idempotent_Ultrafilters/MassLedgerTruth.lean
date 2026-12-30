module

public import Idempotent_Ultrafilters.MassLedgerTables

/-! # Factoring the agreement test through the local sequence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Local

open System.GroundMass Indexing
open scoped symmDiff

variable (d) (q : Syntax N d.B)

variable (t : Member d.B) (m : ℕ)

noncomputable def check (y : Listing.Wire → Bool) :=
  Decidable.decide ((q.program t).reads ((fun w => y (.inl w)),fun j => y (.inr (j/2+1)))
    (q.out t.val m))

def request := (fun z => z ∘ (Dyadic.weave numbers).symm) ⁻¹'
  {y | check d q t m y = y (.inr 0)}

open Law.Cube

theorem request_measurable : MeasurableSet (request d q t m) := by
  have p : Measurable (check d q t m) := by
    apply measurable_to_bool
    change MeasurableSet {y | check d q t m y = true}
    simp only [check,decide_eq_true_eq]
    exact ((cut_measurable Sum.inl).prodMk (cut_measurable fun j => Sum.inr (j/2+1)))
      ((q.program t).measurable_reads _)
  exact (cut_measurable _) (measurableSet_eq_fun p (measurable_pi_apply _))

theorem request_iff (x : Signals N d.B) :
    digits d q t x ∈ request d q t m ↔
      q.test (origin d.model) t m x = x (.inr (origin d.model,t)) := by
  have f : digits d q t x ∘ (Dyadic.weave numbers).symm = wires d q t x := by
    funext j
    simp only [digits,Function.comp_apply,Equiv.apply_symm_apply]
  rw [request,mem_preimage,f,mem_ofPred_eq]
  have own : wires d q t x (.inr 0) = x (.inr (origin d.model,t)) := by
    simp only [wires,Sum.elim_inr,slot,ite_true,Syntax.lookup,dite_eq_left t.property]
  rw [own]
  simp only [check,wires,Sum.elim_inl,Sum.elim_inr,slot,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel,Syntax.test,Syntax.arguments,Syntax.shifted_origin]

noncomputable def result (a : V) (m k : ℕ) :=
  chooseTable d (inputs d q a) (d.equation q (ZFSet.pair ∅ a) m) k

theorem result_term {l} {a : Env l → V} {i j : Env l → ℕ} (ha : Term N a)
    (hi : Number N i) (hj : Number N j) :
    Term N fun u => result d q (a u) (i u) (j u) :=
  chooseTable_term d (inputs_term d q ha)
    (d.equation_term q ((Term.param d.model.empty).pair ha d.model) hi) hj

end Local

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
