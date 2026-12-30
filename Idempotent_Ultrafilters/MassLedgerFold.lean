module

public import Idempotent_Ultrafilters.MassLedgerSyntax

/-! # Uniform solutions to the labelled evaluation equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Model

variable (d) {g b p x y : V}

theorem depends (i : ℕ) (e : ∀ j, edge p j i → readAt x j = readAt y j) :
    d.step g b p i x = d.step g b p i y := by
  by_cases a : opcode p i = 2
  · have eq : inputs p i x = inputs p i y := congrArg omegaGraph
      (funext fun m => e _ ⟨a.ge,m,rfl⟩)
    rw [step,step,eq]
  simp only [step,ite_eq_right a]

def Solves (g b p x : V) : Prop := ∀ i, readAt x i = d.step g b p i x

theorem solution (mg : g ∈ N) (mb : b ∈ N) (mp : p ∈ N) (wf : WellFounded (edge p)) :
    ∃ x ∈ N, d.Solves g b p x := by
  let r : InternalFold.Rules N := {
    needs := edge p
    step := d.step g b p
    edge := edge_def d.model (Term.param mp)
    operation := d.step_term (Term.param mg) (Term.param mb) (Term.param mp)
    restrict := fun i _ _ _ _ => d.depends i
    founded := wf }
  obtain ⟨f,mf,h⟩ := r.solution d.model
  refine ⟨_,mf,fun i => ?_⟩
  rw [readAt_graph]
  exact h i

noncomputable def outputs (g b p : V) (i : ℕ) :=
  ZFSet.sep (fun a => ∃ x ∈ N, d.Solves g b p x ∧ a = readAt x i) d.events

noncomputable def output (g b p : V) (i : ℕ) :=
  d.chooseIn d.events_mem (d.outputs g b p i)

section
variable {k : ℕ} {a g b p x : Env k → V} {i : Env k → ℕ}

theorem solves_def (hg : Term N g) (hb : Term N b) (hp : Term N p) (hx : Term N x) :
    Definable N fun u => d.Solves (g u) (b u) (p u) (x u) := by
  apply allNat d.model
  have j := (first N k).num d.model
  exact (hx.weaken.readAt j d.model).eq
    (d.step_term hg.weaken hb.weaken hp.weaken j hx.weaken)

theorem outputs_term (hg : Term N g) (hb : Term N b) (hp : Term N p) (hi : Number N i) :
    Term N fun u => d.outputs (g u) (b u) (p u) (i u) := by
  apply (Term.param d.events_mem).comprehend d.model
  apply Hierarchy.exValue
  have f := first N (k+1)
  exact (d.solves_def hg.weaken.weaken hb.weaken.weaken hp.weaken.weaken f).and
    ((first N k).weaken.eq (f.readAt hi.lift.lift d.model))

theorem output_term (hg : Term N g) (hb : Term N b) (hp : Term N p) (hi : Number N i) :
    Term N fun u => d.output (g u) (b u) (p u) (i u) :=
  d.chooseIn_term d.events_mem (d.outputs_term hg hb hp hi)

end

theorem output_eq (mg : g ∈ N) (mb : b ∈ N) (mp : p ∈ N) (wf : WellFounded (edge p))
    (mx : x ∈ N) (sol : d.Solves g b p x) (i : ℕ) (ev : d.stage.Event (readAt x i)) :
    d.output g b p i = readAt x i := by
  have m := (d.outputs_term (Term.param mg) (Term.param mb) (Term.param mp)
    (Layout.constant d.model i)).closed Fin.elim0 (fun j => Fin.elim0 j)
  obtain ⟨y,_,hy,eq⟩ := (ZFSet.mem_sep.mp (d.chooseIn_mem d.events_mem m
    (fun _ h => (ZFSet.mem_sep.mp h).1)
    ⟨_,ZFSet.mem_sep.mpr ⟨(d.mem_events _).mpr ev,x,mx,sol,rfl⟩⟩)).2
  refine eq.trans ?_
  clear eq ev m
  induction i using wf.induction with
  | h j ih => rw [hy j,sol j]; exact d.depends j ih

end Model

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
