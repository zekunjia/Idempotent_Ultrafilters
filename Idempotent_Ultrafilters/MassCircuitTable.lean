module

public import Idempotent_Ultrafilters.MassCircuitEvents

/-! # An internal table independent of the ordering of the programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

/-- All internal two-dimensional number arrays lie in this set. -/
noncomputable def pool (N : Set V) := internalPower N
  (ZFSet.prod ZFSet.omega (internalPower N (ZFSet.prod ZFSet.omega ZFSet.omega)))

noncomputable def code (u : ℕ → ℕ → ℕ) : V :=
  omegaGraph fun i => omegaGraph fun j => nat (u i j)

theorem code_mem {u : ℕ → ℕ → ℕ} (h : TransitiveZF N) (m : code u ∈ N) :
    code u ∈ pool N := by
  refine mem_internalPower.mpr ⟨m,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  refine ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega _,mem_internalPower.mpr ⟨?_,?_⟩⟩
  · have a := ((Term.param m).readAt (i := fun _ => i) (Term.param (nat_mem_model h i)) h).closed
      Fin.elim0 (fun j => Fin.elim0 j)
    simpa only [code,readAt_graph] using a
  · intro y hy
    obtain ⟨_,rfl⟩ := mem_omegaGraph.mp hy
    exact ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega _,nat_mem_omega _⟩

theorem pool_mem (h : TransitiveZF N) : pool N ∈ N := by
  have w := Term.param (n := 0) h.infinity
  exact ((w.product ((w.product w h).internalPower h) h).internalPower h).closed
    Fin.elim0 (fun i => Fin.elim0 i)

variable (d : System N W v R)

noncomputable def ledger := ZFSet.sep (fun z => ∃ x ∈ N,
  Solves d (leftPart z) x ∧ rightPart z = d.name (inputs (leftPart z) 0 x))
    (ZFSet.prod (pool N) d.B)

theorem ledger_mem : ledger d ∈ N := by
  have a := (Term.param (pool_mem d.model)).product (Term.param d.labels_mem) d.model (k := 0)
  refine (a.comprehend d.model (fun _ z => ∃ x ∈ N, Solves d (leftPart z) x ∧
    rightPart z = d.name (inputs (leftPart z) 0 x)) ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Hierarchy.exValue
  have p := (first N 0).weaken.leftPart d.model
  have x := first N 1
  exact (solves_def d p x).and (((first N 0).weaken.rightPart d.model).eq
    (d.name_term (inputs_term d.model p (i := fun _ => 0)
      (Term.param (nat_mem_model d.model 0)) x)))

variable {d} {p x : V}

theorem Solves.lookup (e : Solves d p x) (mp : p ∈ pool N) (mx : x ∈ N)
    (wf : WellFounded (edge p)) (op : 2 ≤ opcode p 0) (a : V) :
    ZFSet.pair p a ∈ ledger d ↔ a = d.name (inputs p 0 x) := by
  simp only [ledger,ZFSet.mem_sep,ZFSet.pair_mem_prod,leftPart_pair,rightPart_pair]
  constructor
  · rintro ⟨_,y,_,ey,rfl⟩
    exact congrArg d.name (((matches_refl p 0).agree ey e wf).2 op)
  · rintro rfl
    exact ⟨⟨mp,(e.label (mem_internalPower.mp mp).1 mx wf 0).1⟩,x,mx,e,rfl⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
