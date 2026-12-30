module

public import Idempotent_Ultrafilters.MassLedgerSearchBook
public import Idempotent_Ultrafilters.MassLedgerSpace
public import Idempotent_Ultrafilters.MassVolumeCode

/-! # A uniform stream for a finite window of simultaneous agreements

The underlying separation and its completed mass are defined even on
malformed demands. Only their interpretation will require validity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set Demand

variable {N : Set V} (d : Model N) (f : V → ℕ → V)

def Uniform (N : Set V) (f : V → ℕ → V) :=
  ∀ {l} {a : Env l → V} {m : Env l → ℕ}, Term N a → Number N m →
    Term N fun v => f (a v) (m v)

noncomputable def winStream (a : V) (n : ℕ) : V :=
  omegaGraph fun i => ZFSet.sep (fun x =>
    ∃ m ≤ n, start a ≤ m ∧ nat m ∈ base a ∧
      ∀ j ∈ tests a, x ∈ readAt (f j m) i) d.stage.X

theorem winStream_term (hf : Uniform N f) {l} {a : Env l → V} {n : Env l → ℕ}
    (ta : Term N a) (tn : Number N n) :
    Term N fun v => winStream d f (a v) (n v) := by
  have h := d.model
  unfold winStream
  apply Term.graph_by h
  apply (Term.param d.stage.alg.space).comprehend h
  apply exNat h
  have m := (first N (l+2)).num h
  have i := (first N l).num h
  have u := ((ta.rightPart h).rightPart h).weaken.weaken.weaken
  apply (Diagonal.le m tn.lift.lift.lift).and
  apply (Diagonal.le ((u.rightPart h).num h) m).and
  apply (Term.mem m (u.leftPart h)).and
  apply Tower.ball h (((ta.rightPart h).leftPart h).weaken.weaken.weaken)
  exact (first N (l+1)).weaken.weaken.mem
    ((hf (first N (l+3)) m.lift).readAt i.lift.lift.lift h)

def affordable (a : V) (n : ℕ) :=
  frac (start a) (start a) < mass d.stage.C d.w (winStream d f a n)

theorem affordable_def (hf : Uniform N f) {l} {a : Env l → V} {n : Env l → ℕ}
    (ta : Term N a) (tn : Number N n) :
    Definable N fun v => affordable d f (a v) (n v) := by
  have h := d.model
  have k := (((ta.rightPart h).rightPart h).rightPart h).num h
  exact (Cut.fraction h k k).lt
    (mass_internal h d.stage.alg d.charge (winStream_term d f hf ta tn)) h

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
