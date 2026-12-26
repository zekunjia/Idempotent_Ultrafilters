module

public import Idempotent_Ultrafilters.MassVolume
public import Idempotent_Ultrafilters.MassStreamCode
public import Idempotent_Ultrafilters.MassTail

/-! # A code for the completed charge -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter
open scoped Classical

variable {C X s : V} {w : V → ℝ}

noncomputable def mass (C : V) (w : V → ℝ) (s : V) : ℝ :=
  if Stream C w s then volume w s else 0

theorem Stream.mass_eq (a : Stream C w s) : mass C w s = volume w s :=
  ite_eq_left a

theorem mass_internal (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w) :
    Internal M (mass C w) := by
  intro k x hx
  apply Cut.seq_limit (w := fun v i => if Stream C w (x v) then w (readAt (x v) i) else 0) h
  · exact (hw.coded (hx.weaken.readAt ((first M k).num h) h)).restrict
      (stream_def h alg.family hw.coded hx.weaken)
  · intro v _
    by_cases a : Stream C w (x v)
    · simpa only [a.mass_eq,ite_eq_left a] using a.tendsto h alg hw
    · simpa only [mass,ite_eq_right a] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

theorem positive_def (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)
    {k : ℕ} {s : Env k → V} (hs : Term M s) :
    Definable M fun v => 0 < mass C w (s v) := by
  have z : Number M (fun _ : Env k => 0) := Term.param (nat_mem_model h 0)
  simpa only [frac,Nat.cast_zero,zero_div,Function.comp_id] using (mass_internal h alg hw hs).lower id z z

end Idempotent_Ultrafilters.Universe.Mass
