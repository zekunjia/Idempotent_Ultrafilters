module

public import Idempotent_Ultrafilters.MassLedgerSupply
public import Idempotent_Ultrafilters.MassLedgerInput

/-! # Internal translation of registry coordinates to the original gate ledger -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Supply

variable (h : TransitiveZF N)

/-- The fallback only totalizes the compiler outside the registry. -/
noncomputable def fallback : Layout N :=
  let p := Classical.choice (Program.nonempty h)
  ⟨p,p,p⟩

noncomputable def layoutAt (x : V) : Layout N :=
  if e : x ∈ carrier h then ((index h x).mp e).choose else fallback h

theorem block_at (x : V) : block (layoutAt h x) =
    if x ∈ carrier h then leftPart x else block (fallback h) := by
  unfold layoutAt
  by_cases e : x ∈ carrier h
  · rw [dite_eq_left e,ite_eq_left e]
    obtain ⟨i,_,eq⟩ := ((index h x).mp e).choose_spec
    exact ((congrArg leftPart eq).trans (leftPart_pair _ _)).symm
  rw [dite_eq_right e,ite_eq_right e]

noncomputable def gateKey (x : V) :=
  ZFSet.pair (code (layoutAt h x).matrix) (nat (Nat.pair (num (rightPart x)) 0))

theorem gateKey_term : Endomap N (gateKey h) := by
  intro k a ha
  let L := fallback h
  have f : Term N fun _ : Env k => block L :=
    (Term.param L.shape.inside).pair
      ((Term.param L.tests.inside).pair (Term.param L.directory.inside) h) h
  have b : Term N fun u => block (layoutAt h (a u)) := by
    simp only [block_at]
    exact Model.if_mem ha (Term.param (mem h)) (ha.leftPart h) f
  have m : Term N fun u => code (layoutAt h (a u)).matrix := by
    apply Layout.matrix_term h
    · simpa only [block,leftPart_pair] using b.leftPart h
    · simpa only [block,leftPart_pair,rightPart_pair] using (b.rightPart h).leftPart h
    · simpa only [block,rightPart_pair] using (b.rightPart h).rightPart h
  exact m.pair (Layout.pair_term h ((ha.rightPart h).num h) (Layout.constant h 0)) h

theorem gateKey_eq (g : Member (masks N)) (t : Member (carrier h)) :
    ZFSet.pair g.val (gateKey h t.val) = LiteralCharge.key (.inr (g,representative h t)) := by
  obtain ⟨L,i,hi,e⟩ := (index h _).mp t.property
  have a : address (layoutAt h t.val) i = address L i := by
    rw [address,block_at,ite_eq_left t.property,e,address,leftPart_pair]
  rw [gateKey,(inject a).1,representative,(has_position h t).choose_spec L i hi e,e,
    address,rightPart_pair,num_nat]
  rfl

variable (d : System N W v R)

/-- Sentences about the bits at a translated term use the old internal
gate ledger. Seed bits are copied unchanged. -/
noncomputable def assignment (x : V) :=
  ZFSet.sep (fun a => (a ∈ ZFSet.omega ∧ a ∈ x) ∨
    (a ∉ ZFSet.omega ∧ LiteralCharge.onBit d
      (ZFSet.pair (leftPart a) (gateKey d.model (rightPart a))) x))
    (coords N (carrier d.model))

theorem assignment_term : Endomap N (assignment d) := by
  intro k x hx
  have a := first N k
  have o := a.mem (Term.param d.model.infinity)
  apply (Term.param (coords_mem d.model (mem d.model))).comprehend d.model
  exact (o.and (a.mem hx.weaken)).or (o.neg.and (LiteralCharge.onBit_def d
    ((a.leftPart d.model).pair (gateKey_term d.model (a.rightPart d.model)) d.model) hx.weaken))

theorem assignment_mem {x : V} (hx : x ∈ world N d.H) :
    assignment d x ∈ world N (carrier d.model) :=
  mem_internalPower.mpr ⟨Endomap.closed (assignment_term d) (mem_internalPower.mp hx).1,
    fun _ a => (ZFSet.mem_sep.mp a).1⟩

end Supply

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
