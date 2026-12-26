module

public import Idempotent_Ultrafilters.LawSingleLedger

/-! # Computing ground test gates in a larger transitive domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set Words Law.Orbit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {c : Word ↪ ℕ} {C : Listing}

set_option synthInstance.maxSize 512

noncomputable def flag (P : Prop) := ZFSet.sep (fun _ => P) (nat 1)

theorem flag_mem (P : Prop) : nat 0 ∈ flag P ↔ P := by
  rw [flag,ZFSet.mem_sep]
  exact and_iff_right (nat_mem.mpr Nat.zero_lt_one)

theorem flag_term (h : TransitiveZF W) {k} {P : Env k → Prop} (a : Definable W P) :
    Term W fun z => flag (P z) :=
  (Term.param (nat_mem_model h 1)).comprehend h (fun z _ => P z)
    (a.reindex Fin.succ)

/-- Gate outputs are truth values. Their definition uses only the mask
and the positive oracle table; it does not access a generic filter. -/
noncomputable def gate (Z O p : V) (k : ℕ) (x : V) : V :=
  if opcode p k = 0 then ∅
  else if opcode p k = 1 then flag (nat (port p k 0) ∈ Z)
  else if opcode p k = 2 then flag (¬ ∃ m, nat 0 ∈ readAt x (port p k m))
  else flag (ZFSet.pair p (nat k) ∈ O)

variable {Z O p : V}

theorem gate_term (h : TransitiveZF W) (mz : Z ∈ W) (mo : O ∈ W)
    {k} {u x : Env k → V} {i : Env k → ℕ} (hu : Term W u) (hi : Number W i) (hx : Term W x) :
    Term W fun a => gate Z O (u a) (i a) (x a) := by
  have idx := opcode_term h hu hi
  have dig := port_term h hu hi (j := fun _ => 0) (Term.param (nat_mem_model h 0))
  apply switch_term h idx 0 (Term.param h.empty)
  apply switch_term h idx 1 (flag_term h (dig.mem (Term.param mz)))
  apply switch_term h idx 2 _ (flag_term h ((Term.param mo).relation hu hi h))
  apply flag_term h
  apply Definable.neg
  apply exNat h
  exact (Term.param (nat_mem_model h 0)).mem (hx.weaken.readAt
    (port_term h hu.weaken hi.lift ((first W k).num h)) h)

theorem gate_equiv (Z O p : V) (i : ℕ) {x y : V}
    (e : ∀ j, edge p j i → readAt x j = readAt y j) :
    gate Z O p i x = gate Z O p i y := by
  by_cases op : opcode p i = 2
  · have t (m : ℕ) := e _ ⟨op.ge,m,rfl⟩
    simp only [gate,t]
  simp only [gate,ite_eq_right op]

def Evaluated (Z O p x : V) : Prop := ∀ k, readAt x k = gate Z O p k x

theorem evaluated_def (h : TransitiveZF W) (mz : Z ∈ W) (mo : O ∈ W)
    {k} {u x : Env k → V} (hu : Term W u) (hx : Term W x) :
    Definable W fun v => Evaluated Z O (u v) (x v) := by
  unfold Evaluated
  apply allNat h
  have i := (first W k).num h
  exact (hx.weaken.readAt i h).eq (gate_term h mz mo hu.weaken i hx.weaken)

theorem evaluated (h : TransitiveZF W) (mz : Z ∈ W) (mo : O ∈ W)
    (mp : p ∈ W) (wf : WellFounded (edge p)) : ∃ x ∈ W, Evaluated Z O p x := by
  let r : InternalFold.Rules W := {
    needs := edge p
    step := gate Z O p
    edge := edge_def h (Term.param mp)
    operation := gate_term h mz mo (Term.param mp)
    restrict := fun i _ _ _ _ e => gate_equiv Z O p i e
    founded := wf }
  obtain ⟨f,mf,g⟩ := r.solution h
  refine ⟨_,mf,fun i => ?_⟩
  rw [readAt_graph]
  exact g i

namespace Presentation

variable (L : Presentation N W c C) {z : Law.Sample} {A : Set ℕ}

theorem gate_correct (ma : c ⁻¹' A = support z.1) {i : ℕ}
    (oracle : ∀ k, 3 ≤ opcode (L.program i).raw k →
      (ZFSet.pair (L.program i).raw (nat k) ∈ O ↔ L.truth i k z))
    {x : V} (e : Evaluated (real A) O (L.program i).raw x) (k : ℕ) :
    nat 0 ∈ readAt x k ↔ L.truth i k z := by
  induction k using (L.program i).founded.induction with
  | h k ih =>
    rw [e k,gate]
    split
    · exact iff_of_false (ZFSet.notMem_empty _) (L.empty _ _ ‹_› z)
    split
    · obtain ⟨w,eq,d⟩ := L.atom i k ‹_›
      rw [flag_mem,mem_real,eq,d]
      exact Set.ext_iff.mp ma w
    split
    · rename_i op
      rw [flag_mem,L.nor _ _ op]
      exact not_congr (exists_congr fun m => ih _ ⟨op.ge,m,rfl⟩)
    rw [flag_mem]
    exact oracle k (by omega)

end Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
