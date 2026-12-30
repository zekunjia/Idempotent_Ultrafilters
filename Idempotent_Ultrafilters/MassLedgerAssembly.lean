module

public import Idempotent_Ultrafilters.MassLedgerChoose
public import Idempotent_Ultrafilters.MassLedgerStack

/-! # One labelled gate list and its countable NOR -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Realization

variable {z : Realization d}

theorem assemble (u : Member d.B) {x : ℕ → V} (mx : omegaGraph x ∈ N)
    {A : ℕ → Set d.Sample} (m : ∀ i, z.Meaning (x i) (A i)) (a : ∀ i, z.Express (A i)) :
    ∃ (Q : Program N) (r : V), r ∈ N ∧ opcode Q.raw 1 = 2 ∧
      (∀ i, port Q.raw 0 i = port Q.raw 1 i) ∧
      ∀ i, z.body Q r (port Q.raw 0 i) =ᵐ[z.law.toMeasure] A i := by
  obtain ⟨f,k,b,mf,mk,mb,q⟩ := select u mx m a
  obtain ⟨Q,r,mr,op,eq,ports⟩ := Program.stack_dict d.model f k b mf mk mb
  refine ⟨Q,r,mr,op,eq,fun i => ?_⟩
  filter_upwards [q i] with y hy
  exact (ports (z.seed y) (z.answers y) i).trans hy

theorem nor (u : Member d.B) (x : ℕ → V) (mx : omegaGraph x ∈ N)
    (A : ℕ → Set d.Sample) (m : ∀ i, z.Meaning (x i) (A i)) (a : ∀ i, z.Express (A i)) :
    z.Express (⋃ i, A i)ᶜ := by
  obtain ⟨Q,r,mr,op,eq,ports⟩ := assemble u mx m a
  refine ⟨Q,r,1,mr,(z.body_meaning u Q mr 1).congr ?_⟩
  filter_upwards [ae_all_iff.mpr ports] with y hy
  simp only [body,mem_ofPred_eq,mem_compl_iff,mem_iUnion]
  rw [Q.reads_eq,op]
  simp only [OfNat.ofNat_ne_zero,ite_false,ite_true]
  exact not_congr (exists_congr fun i => by rw [← eq]; exact hy i)

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
