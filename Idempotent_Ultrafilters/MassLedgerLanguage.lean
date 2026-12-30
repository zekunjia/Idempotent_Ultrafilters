module

public import Idempotent_Ultrafilters.MassLedgerMeaning
public import Idempotent_Ultrafilters.MassLedgerGeneric
public import Idempotent_Ultrafilters.LawGroundSeries

/-! # Ground instruction witnesses for events in the completed measure algebra -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Realization

variable (z : Realization d)

noncomputable def seed (y : d.Sample) (i : Word) := z.raw y (.inl (numbers i))

noncomputable def answers (y : d.Sample) :=
  Syntax.lookup (origin d.model) (z.raw y)

def body (P : Program N) (b : V) (k : ℕ) : Set d.Sample :=
  {y | P.reads (z.seed y,fun j => z.answers y (readAt b j)) k}

def Express (A : Set d.Sample) : Prop :=
  ∃ (P : Program N) (b : V) (k : ℕ), b ∈ N ∧ z.Meaning
    (d.output ∅ b (Layout.Graft.Native.bank P d.model).raw (Layout.Graft.twice k)) A

theorem body_meaning (t : Member d.B) (P : Program N) {b : V} (mb : b ∈ N) (k : ℕ) :
    z.Meaning (d.output ∅ b (Layout.Graft.Native.bank P d.model).raw (Layout.Graft.twice k))
      (z.body P b k) := by
  let h := d.model
  let Q := Layout.Graft.Native.bank P h
  let q : Syntax N d.B := {
    prog := fun _ => Q.raw
    input := fun _ => b
    out := fun _ _ => Layout.Graft.twice k
    prog_term := fun _ => Term.param Q.inside
    input_term := fun _ => Term.param mb
    out_term := fun _ _ => Layout.constant h _
    compiled := fun _ => ⟨Q,rfl⟩ }
  have eq : q.program t = Q := Program.raw_inj (q.program_eq t)
  have a := z.at_test q (origin h) t 0
  simp only [Model.test,leftPart_pair,rightPart_pair] at a
  apply a.congr
  refine Eventually.of_forall fun y => ?_
  simp only [mem_ofPred_eq,Syntax.test,eq,decide_eq_true_eq,body]
  have e : q.arguments (origin h) t (z.raw y) =
      (z.seed y,fun j => z.answers y (readAt b (j/2))) := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [Syntax.arguments,seed,Syntax.shifted,origin]
  rw [e]
  exact Layout.Graft.Native.reads P h (z.seed y,fun j => z.answers y (readAt b j)) k

variable {z} {A C : Set d.Sample} {s t : V}

theorem Express.congr (a : z.Express A) (e : A =ᵐ[z.law.toMeasure] C) : z.Express C := by
  obtain ⟨p,b,k,m,q⟩ := a
  exact ⟨p,b,k,m,q.congr e⟩

theorem Meaning.refines (a : z.Meaning s A) (b : z.Meaning t C)
    (e : A ≤ᵐ[z.law.toMeasure] C) : Below d.w s t := by
  have p := a.diff b
  have u := p.event.2.tendsto d.model d.stage.alg d.charge
  have q : volume d.stage.w (Mass.diff s t) = 0 :=
    p.volume_eq.symm.trans ((measureReal_eq_zero_iff
      (measure_ne_top z.law.toMeasure _)).mpr (ae_subset.mp e))
  simp only [q,readAt_diff] at u
  exact u

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
