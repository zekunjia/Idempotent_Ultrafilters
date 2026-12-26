module

public import Idempotent_Ultrafilters.MassActive
public import Idempotent_Ultrafilters.MassRowCode
public import Idempotent_Ultrafilters.MassWindowCompact

/-! # Return windows for translated answer equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

variable {H B U F : V} {k : ℕ}

def Equation (M : Set V) (H a : V) (m i : ℕ) (x : V) : Prop :=
  a ∈ x ↔ turn M H (leftPart a) x ∈ readAt (row M (coords M H) (rightPart a) m) i

def Test (M : Set V) (H F : V) (m i : ℕ) (x : V) :=
  ∀ a ∈ F, Equation M H a m i x

noncomputable def trial (M : Set V) (H F U : V) (k n i : ℕ) : V :=
  ZFSet.sep (fun x => ∃ m ≤ n, k ≤ m ∧ nat m ∈ U ∧ Test M H F m i x) (world M H)

@[simp] theorem mem_trial {x : V} {n i : ℕ} :
    x ∈ trial M H F U k n i ↔
      x ∈ world M H ∧ ∃ m ≤ n, k ≤ m ∧ nat m ∈ U ∧ Test M H F m i x :=
  ZFSet.mem_sep

theorem equation_def (h : TransitiveZF M) (mh : H ∈ M)
    {l} {a x : Env l → V} {m i : Env l → ℕ} (ta : Term M a)
    (tm : Number M m) (ti : Number M i) (tx : Term M x) :
    Definable M fun v => Equation M H (a v) (m v) (i v) (x v) :=
  (ta.mem tx).iff ((turn_term h (Term.param mh) (ta.leftPart h) tx).mem
    ((row_term h (Term.param (coords_mem h mh)) (ta.rightPart h) tm).readAt ti h))

theorem test_def (h : TransitiveZF M) (mh : H ∈ M)
    {l} {f x : Env l → V} {m i : Env l → ℕ} (tf : Term M f)
    (tm : Number M m) (ti : Number M i) (tx : Term M x) :
    Definable M fun v => Test M H (f v) (m v) (i v) (x v) :=
  Tower.ball h tf _ (equation_def h mh (first M l) tm.lift ti.lift tx.weaken)

theorem trial_term (h : TransitiveZF M) (mh : H ∈ M)
    {l} {f u : Env l → V} {k n i : Env l → ℕ} (tf : Term M f) (tu : Term M u)
    (tk : Number M k) (tn : Number M n) (ti : Number M i) :
    Term M fun v => trial M H (f v) (u v) (k v) (n v) (i v) := by
  apply (Term.param (world_mem h mh)).comprehend h
  apply exNat h
  have m := (first M (l+1)).num h
  exact (Diagonal.le m tn.lift.lift).and ((Diagonal.le tk.lift.lift m).and
    ((Term.mem m tu.weaken.weaken).and
      (test_def h mh tf.weaken.weaken m ti.lift.lift (first M l).weaken)))

def Ready (M : Set V) (H B : V) (w : V → ℝ) (t : V) :=
  ∀ m, Stream (active M H B) w (row M (coords M H) t m)

def Good (M : Set V) (H W B : V) (w : V → ℝ) :=
  Invariant M H B w ∧ (∀ t ∈ B, Ready M H B w t) ∧
  ∀ F, FiniteV F → F ⊆ ZFSet.prod (masks M) B → ∀ U ∈ W, ∀ k,
    Exhausts w (trial M H F U k)

end Idempotent_Ultrafilters.Universe.Mass
