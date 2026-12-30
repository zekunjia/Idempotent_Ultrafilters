module

public import Idempotent_Ultrafilters.LawLiteralMarginal
public import Idempotent_Ultrafilters.LawLayoutTests
public import Idempotent_Ultrafilters.LawAbsoluteListing

/-! # Ground-model evaluation of Borel probabilities

The second block of a sample can be any ground sequence of answer
coordinates. Evaluate a Boolean code in the completed ground charge
algebra, before passing to an outer countable listing. Unions use
the internal least-upper-bound operation, not an external choice of
sets representing the subevents.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

variable (d : System N W v R)

noncomputable def step (b p : V) (i : ℕ) (x : V) : V :=
  if opcode p i = 0 then constant ∅
  else if opcode p i = 1 then d.seed (port p i 0)
  else if opcode p i = 2 then Mass.diff (constant d.stage.X) (d.merge (inputs p i x))
  else d.answer (readAt b (i/2))

theorem step_term {k} {b p x : Env k → V} {i : Env k → ℕ}
    (hb : Term N b) (hp : Term N p) (hi : Number N i) (hx : Term N x) :
    Term N fun u => step d (b u) (p u) (i u) (x u) := by
  have h := d.model
  have c := opcode_term h hp hi
  apply switch_term h c 0 (Term.param d.visible_empty.event.1)
  apply switch_term h c 1 (d.seed_term (port_term h hp hi (Layout.constant h 0)))
  exact switch_term h c 2
    (diff_term h (Term.param d.visible_all.event.1) (d.merge_term (inputs_term h hp hi hx)))
    (d.answer_term (hb.readAt (Layout.half_term h hi) h))

variable {b p x y : V}

theorem depends (i : ℕ) (e : ∀ j, edge p j i → readAt x j = readAt y j) :
    step d b p i x = step d b p i y := by
  by_cases a : opcode p i = 2
  · have eq : inputs p i x = inputs p i y := congrArg omegaGraph
      (funext fun m => e _ ⟨a.ge,m,rfl⟩)
    rw [step,step,eq]
  simp only [step,ite_eq_right a]

noncomputable def rules (mb : b ∈ N) (mp : p ∈ N) (wf : WellFounded (edge p)) :
    InternalFold.Rules N where
  needs := edge p
  step := step d b p
  edge := edge_def d.model (Term.param mp)
  operation := step_term d (Term.param mb) (Term.param mp)
  restrict i _ _ _ _ := depends d i
  founded := wf

def Computes (b p x : V) : Prop := ∀ i, readAt x i = step d b p i x

theorem computes_def {k} {b p x : Env k → V} (hb : Term N b) (hp : Term N p) (hx : Term N x) :
    Definable N fun u => Computes d (b u) (p u) (x u) := by
  apply allNat d.model
  have i := (first N k).num d.model
  exact (hx.weaken.readAt i d.model).eq (step_term d hb.weaken hp.weaken i hx.weaken)

theorem computes (mb : b ∈ N) (mp : p ∈ N) (wf : WellFounded (edge p)) :
    ∃ x ∈ N, Computes d b p x := by
  obtain ⟨f,mf,h⟩ := (rules d mb mp wf).solution d.model
  refine ⟨_,mf,fun i => ?_⟩
  rw [readAt_graph]
  exact h i

variable (P : Program N)

def body (i : ℕ) : Set Law.Sample := {z | P.reads (Layout.External.spread z) i}

theorem measurable (i : ℕ) : MeasurableSet (body P i) :=
  (show Measurable Layout.External.spread from by unfold Layout.External.spread; fun_prop)
    (P.measurable_reads i)

/-- All Borel sets admit such syntax in the ambient universe. -/
theorem complete {A : Set Law.Sample} (ha : MeasurableSet A) :
    ∃ (P : Program (univ : Set V)) (i : ℕ), body P i = A := by
  obtain ⟨q,h⟩ := Tree.complete ha
  let F : Layout.External.Family := fun _ _ => q
  refine ⟨Layout.External.testsTable F,
    port (Layout.External.testsTable F).raw
      (port Layout.External.directoryTable.raw 1 1) 0,Set.ext fun z => ?_⟩
  simpa only [Program.test,decide_eq_true_eq,body,mem_ofPred_eq,preimage_id] using!
    (Layout.External.reads_test F z 0 0).trans (h z)

variable (a : ℕ → Member d.B)

noncomputable def labels := omegaGraph fun j => (a j).val

theorem meaning (mx : x ∈ N) (e : Computes d (labels d a) P.raw x) (i : ℕ) :
    d.Meaning (readAt x i) (sample numbers.toEmbedding a ⁻¹' body P i) := by
  induction i using P.founded.induction with
  | h i ih =>
    rw [e i,step]
    simp only [body,preimage_ofPred_eq,Program.reads_eq P _ i]
    split
    · simpa using d.visible_empty.meaning
    split
    · simpa only [sample,Equiv.toEmbedding_apply,Equiv.apply_symm_apply,Layout.External.spread]
        using (d.seed_visible (port P.raw i 0)).meaning
    split
    · rename_i h
      have u (j) : d.Meaning (readAt (inputs P.raw i x) j)
          (sample numbers.toEmbedding a ⁻¹' body P (port P.raw i j)) := by
        rw [input_at]
        exact ih _ ⟨h.ge,j,rfl⟩
      apply (Meaning.merge (inputs_mem d.model P.inside mx i) u).compl.congr
      exact Eventually.of_forall fun y => by simp only [mem_compl_iff,mem_iUnion,
        mem_preimage,body,mem_ofPred_eq]
    · rw [labels,readAt_graph]
      exact (d.answer_visible (a (i/2))).meaning

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
