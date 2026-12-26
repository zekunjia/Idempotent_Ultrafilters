module

public import Idempotent_Ultrafilters.MassCircuitCode

/-! # Internal evaluation by fixed choice operations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R)

/-- Empty event, input bit, countable NOR, or answer to the sequence of inputs. -/
noncomputable def step (p : V) (i : ℕ) (x : V) : V :=
  if opcode p i = 0 then constant ∅
  else if opcode p i = 1 then d.seed (port p i 0)
  else if opcode p i = 2 then Mass.diff (constant d.stage.X) (d.merge (inputs p i x))
  else d.answer (d.name (inputs p i x))

theorem step_term {k} {p x : Env k → V} {i : Env k → ℕ}
    (hp : Term N p) (hi : Number N i) (hx : Term N x) :
    Term N fun u => step d (p u) (i u) (x u) := by
  have h := d.model
  have t := inputs_term h hp hi hx
  have c := opcode_term h hp hi
  apply switch_term h c 0 (Term.param d.visible_empty.event.1)
  apply switch_term h c 1 (d.seed_term (port_term h hp hi (j := fun _ => 0)
    (Term.param (nat_mem_model h 0))))
  exact switch_term h c 2 (diff_term h (Term.param d.visible_all.event.1) (d.merge_term t))
    (d.answer_term (d.name_term t))

variable {p x y : V}

theorem restrict (i : ℕ) (e : ∀ j, edge p j i → readAt x j = readAt y j) :
    step d p i x = step d p i y := by
  by_cases a : opcode p i = 0
  · simp [step,a]
  by_cases b : opcode p i = 1
  · simp [step,b]
  have eq : inputs p i x = inputs p i y := congrArg omegaGraph
    (funext fun m => e _ ⟨by omega,m,rfl⟩)
  rw [step,step,eq]

noncomputable def rules (mp : p ∈ N) (wf : WellFounded (edge p)) : InternalFold.Rules N where
  needs := edge p
  step := step d p
  edge := edge_def d.model (Term.param mp)
  operation := step_term d (Term.param mp)
  restrict i _ _ _ _ := restrict d i
  founded := wf

def Solves (p x : V) : Prop := ∀ i, readAt x i = step d p i x

theorem solves_def {k} {p x : Env k → V} (hp : Term N p) (hx : Term N x) :
    Definable N fun u => Solves d (p u) (x u) := by
  unfold Solves
  apply allNat d.model
  have i := (first N k).num d.model
  exact (hx.weaken.readAt i d.model).eq (step_term d hp.weaken i hx.weaken)

theorem solution (mp : p ∈ N) (wf : WellFounded (edge p)) :
    ∃ x ∈ N, Solves d p x := by
  obtain ⟨f,mf,h⟩ := (rules d mp wf).solution d.model
  refine ⟨_,mf,fun i => ?_⟩
  rw [readAt_graph]
  exact h i

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
