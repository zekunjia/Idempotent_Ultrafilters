module

public import Idempotent_Ultrafilters.LawGroundApproxTable

/-! # Choosing finite approximations by an internal comparison of charges -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


variable (d : System N W v R)

noncomputable def expose (D t : V) :=
  ZFSet.sep (fun x =>
    ZFSet.sep (fun j => x ∈ readAt D (num j)) (leftPart t) ∈ rightPart t) d.stage.X

noncomputable def toggle (s t : V) := Mass.join (Mass.diff s t) (Mass.diff t s)

noncomputable def tolerance (k : ℕ) := frac 1 (2 ^ k)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance frac
  positivity

theorem tolerance_lt (k : ℕ) : tolerance k < (1/2 : ℝ) ^ k := by
  rw [one_div,inv_pow,← one_div]
  simp only [tolerance,frac,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

noncomputable def choices (D s : V) (k : ℕ) :=
  ZFSet.sep (fun t => FiniteV (leftPart t) ∧
    mass d.stage.C d.w (toggle (constant (expose d D t)) s) < tolerance k) (tables N)

noncomputable def select (D s : V) (k : ℕ) :=
  d.chooseIn (tables_mem d.model) (choices d D s k)

variable {l : ℕ} {D s t : Env l → V} {k : Env l → ℕ}

theorem expose_term (hD : Term N D) (ht : Term N t) :
    Term N fun u => expose d (D u) (t u) := by
  have h := d.model
  apply (Term.param d.stage.alg.space).comprehend h
  exact (((ht.leftPart h).weaken.comprehend h
    (fun u j => u 0 ∈ readAt (D (drop u)) (num j))
    ((first N l).weaken.mem (hD.weaken.weaken.readAt ((first N (l+1)).num h) h))).mem
    (ht.rightPart h).weaken)

theorem toggle_term (h : TransitiveZF N) (hs : Term N s) (ht : Term N t) :
    Term N fun u => toggle (s u) (t u) :=
  join_term h (diff_term h hs ht) (diff_term h ht hs)

theorem choices_term (hD : Term N D) (hs : Term N s) (hk : Number N k) :
    Term N fun u => choices d (D u) (s u) (k u) := by
  have h := d.model
  apply (Term.param (tables_mem h)).comprehend h
  apply (finiteV_def h ((first N l).leftPart h)).and
  have p := constant_term h (expose_term d hD.weaken (first N l))
  exact (mass_internal h d.stage.alg d.charge (toggle_term h p hs.weaken)).lt
    (Cut.fraction h (Layout.constant h 1) (exponentiation h (Layout.constant h 2) hk.lift)) h

theorem select_term (hD : Term N D) (hs : Term N s) (hk : Number N k) :
    Term N fun u => select d (D u) (s u) (k u) :=
  d.chooseIn_term (tables_mem d.model) (choices_term d hD hs hk)

theorem selected {D s : V} {k : ℕ} (mD : D ∈ N) (ms : s ∈ N)
    (ne : ∃ t, t ∈ choices d D s k) : select d D s k ∈ choices d D s k := by
  have m := (choices_term d (Term.param mD) (Term.param ms) (Layout.constant d.model k)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  exact d.chooseIn_mem (tables_mem d.model) m (fun _ e => (ZFSet.mem_sep.mp e).1) ne

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
