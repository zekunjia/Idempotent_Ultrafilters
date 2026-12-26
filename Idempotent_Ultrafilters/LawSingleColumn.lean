module

public import Idempotent_Ultrafilters.LawSingleGates
public import Idempotent_Ultrafilters.LawSingleRecovery

/-! # Outer availability of every test column -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Presentation

open ForcingName Set Words Law.Orbit

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {c : Word ↪ ℕ} {C : Listing} {z : Law.Sample} {A : Set ℕ}

set_option synthInstance.maxSize 512

variable (L : Presentation N W c C) (d : System N W v R)

/-- Test evaluation on a coded sample does not require the enumeration
or the sample to belong to the smaller ground. -/
theorem column_mem (h : TransitiveZF W) (inc : N ⊆ W)
    (ma : A ∈ reals W) (seed : c ⁻¹' A = support z.1)
    (mz : {i | z.2 i = true} ∈ reals W) (hz : L.Respects d z) (j : ℕ) :
    {i | C.tests i z j = true} ∈ reals W := by
  have consistent : Consistent C z.2 := fun i k t => hz i k (L.coherent d i k t)
  obtain ⟨O,mo,oracle⟩ := L.oracle_table d h inc mz hz
  let a := omegaGraph fun i => (L.program i).raw
  have pred : Definable W fun w : Env 1 => ∃ x ∈ W,
      Evaluated (real A) O (readAt a (num (w 0))) x ∧
      nat 0 ∈ readAt x (port (readAt a (num (w 0))) 0 j) := by
    apply Hierarchy.exValue
    have i := ((first W 0).num h).lift
    have u := (Term.param L.available).readAt i h
    have z0 := Term.param (n := 2) (nat_mem_model h 0)
    have k := port_term h u (i := fun _ => 0) z0 (j := fun _ => j) (Term.param (nat_mem_model h j))
    exact (evaluated_def h (mem_reals.mp ma) mo u (first W 1)).and
      (z0.mem ((first W 1).readAt k h))
  have read : Definable W fun w : Env 1 => C.tests (num (w 0)) z j = true := by
    apply pred.congr
    intro w _
    let i := num (w 0)
    rw [show readAt a (num (w 0)) = (L.program i).raw from readAt_graph _ i,
      ← L.test i j z consistent]
    constructor
    · rintro ⟨x,_,e,b⟩
      exact (L.gate_correct seed (oracle i) e _).mp b
    intro b
    obtain ⟨x,mx,e⟩ := evaluated h (mem_reals.mp ma) mo (inc (L.program i).inside)
      (L.program i).founded
    exact ⟨x,mx,e,(L.gate_correct seed (oracle i) e _).mpr b⟩
  exact (realAbstraction h (fun _ : Env 0 => fun i => C.tests i z j = true) read).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem respects_of_single {X : Set ℕ}
    (p : d.Single (L.labels d) c C.tests X z) : L.Respects d z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := p
  exact eq

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Presentation
