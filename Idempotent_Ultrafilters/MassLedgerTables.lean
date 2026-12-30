module

public import Idempotent_Ultrafilters.MassLedgerLocal

/-! # A ground choice function for local truth tables -/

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

noncomputable def regionAt (D t : V) :=
  ZFSet.sep (fun x =>
    ZFSet.sep (fun j => x ∈ readAt D (num j)) (leftPart t) ∈ rightPart t) d.stage.X

noncomputable def admissible (D s : V) (k : ℕ) :=
  ZFSet.sep (fun t => FiniteV (leftPart t) ∧
    mass d.stage.C d.w (toggle (constant (regionAt d D t)) s) < tolerance k) (System.GroundMass.tables N)

noncomputable def chooseTable (D s : V) (k : ℕ) :=
  d.chooseIn (System.GroundMass.tables_mem d.model) (admissible d D s k)

variable {l : ℕ} {D s t : Env l → V} {k : Env l → ℕ}

theorem regionAt_term (hD : Term N D) (ht : Term N t) :
    Term N fun u => regionAt d (D u) (t u) := by
  have h := d.model
  apply (Term.param d.stage.alg.space).comprehend h
  exact (((ht.leftPart h).weaken.comprehend h
    (fun u j => u 0 ∈ readAt (D (drop u)) (num j))
    ((first N l).weaken.mem (hD.weaken.weaken.readAt ((first N (l+1)).num h) h))).mem
    (ht.rightPart h).weaken)

theorem admissible_term (hD : Term N D) (hs : Term N s) (hk : Number N k) :
    Term N fun u => admissible d (D u) (s u) (k u) := by
  have h := d.model
  apply (Term.param (System.GroundMass.tables_mem h)).comprehend h
  apply (finiteV_def h ((first N l).leftPart h)).and
  have p := constant_term h (regionAt_term d hD.weaken (first N l))
  exact (mass_internal h d.stage.alg d.charge (toggle_term h p hs.weaken)).lt
    (Cut.fraction h (Layout.constant h 1) (exponentiation h (Layout.constant h 2) hk.lift)) h

theorem chooseTable_term (hD : Term N D) (hs : Term N s) (hk : Number N k) :
    Term N fun u => chooseTable d (D u) (s u) (k u) :=
  d.chooseIn_term (System.GroundMass.tables_mem d.model) (admissible_term d hD hs hk)

theorem chosen {D s : V} {k : ℕ} (mD : D ∈ N) (ms : s ∈ N)
    (ne : ∃ t, t ∈ admissible d D s k) : chooseTable d D s k ∈ admissible d D s k := by
  have m := (admissible_term d (Term.param mD) (Term.param ms) (Layout.constant d.model k)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  exact d.chooseIn_mem (System.GroundMass.tables_mem d.model) m (fun _ e => (ZFSet.mem_sep.mp e).1) ne

theorem read_region (t : Member d.B) (u : V) :
    regionAt d (inputs d q t.val) u =
      ZFSet.sep (fun x => digits d q t (d.raw x) ∈ table u) d.stage.X := by
  ext x
  rw [regionAt,ZFSet.mem_sep,ZFSet.mem_sep]
  apply and_congr_right
  intro hx
  simp only [table,System.GroundMass.trace,mem_ofPred_eq,read d q t hx]

variable (z : Realization d) (a : Member d.B)

theorem price {u : V} (fin : FiniteV (leftPart u)) :
    z.Meaning (constant (regionAt d (inputs d q a.val) u))
      ((digits d q a ∘ z.raw) ⁻¹' table u) := by
  have cl := (clopen fin).preimage (continuous d q a)
  rw [read_region]
  apply z.meaning_of_read (d.stage.constant_event (d.raw_active _ cl))
    (cl.preimage z.raw_continuous)
  intro i x hx
  rw [mem_preimage,z.raw_bits _ _ hx,readAt_constant,ZFSet.mem_sep,
    and_iff_right hx]

theorem cost {u s : V} {A : Set d.Sample} (fin : FiniteV (leftPart u)) (p : z.Meaning s A) :
    mass d.stage.C d.w (toggle (constant (regionAt d (inputs d q a.val) u)) s) =
      z.law.toMeasure.real (((digits d q a ∘ z.raw) ⁻¹' table u) ∆ A) := by
  have t := price d q z a fin
  have e := (t.diff p).join (p.diff t)
  exact e.event.2.mass_eq.trans e.volume_eq.symm

end Local

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
