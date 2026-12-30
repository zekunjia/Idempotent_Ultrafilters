module

public import Idempotent_Ultrafilters.LawProgramListing
public import Idempotent_Ultrafilters.LawReindexCompiled

/-! # Completeness from the actual query terms of the ground programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

set_option synthInstance.maxSize 512

theorem complete_programs (hm : N.Countable) (hv : univ ∈ v) {f : ℕ → Program N}
    (onto : Function.Surjective f) : d.Complete (fun i => (f i).tag d) := by
  intro a
  obtain ⟨P,b⟩ := d.compiled hm hv a
  obtain ⟨i,rfl⟩ := onto P
  refine ⟨i,fun m => ?_⟩
  have x := (Visible.row d a m).meaning
  exact ⟨x.of_ae_subset (b m) (Eventually.of_forall fun _ => id),(b m).of_ae_subset x (Eventually.of_forall fun _ => id)⟩

theorem complete_gates (hm : N.Countable) (hv : univ ∈ v)
    (f : ℕ → Program N) (k : ℕ → ℕ)
    (cover : ∀ P : Program N, ∃ i, f i = P ∧ k i = 0) :
    d.Complete (fun i => (f i).gateLabel d (k i)) := by
  choose g a b using cover
  have onto : Function.Surjective f := fun P => ⟨_,a P⟩
  apply (d.complete_programs hm hv onto).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨g (f i),by dsimp; rw [b,a]; rfl⟩

/-- A listing that contains the decoded query terms covers every native
row, even if its instructions, indices, and labels are different. -/
theorem complete_of_terms (hm : N.Countable) (hv : univ ∈ v)
    {C : Listing} {s : ℕ → Member d.B} (a : Interprets d.law numbers.toEmbedding s C.tests)
    (cover : ∀ P : Program N, ∀ j, 3 ≤ opcode P.raw j → P.tree j ∈ range C.term)
    {p : ℕ → Program N} (mp : omegaGraph (fun i => (p i).raw) ∈ W)
    (onto : Function.Surjective p) (h : TransitiveZF W) :
    d.Complete s := by
  obtain ⟨f,k,_,_,op,all⟩ := Program.enumerate_nodes h p mp onto
  obtain ⟨L,e,b⟩ := Program.listing d f k op all
  have q := d.complete_gates hm hv f k (fun P => all P _ P.root)
  apply q.transfer hm hv b a
  rintro _ ⟨i,rfl⟩
  rw [e]
  exact cover _ _ (op i)

theorem coherent_answers (hm : N.Countable) (hv : univ ∈ v)
    {C : Listing} {s : ℕ → Member d.B} (a : Interprets d.law numbers.toEmbedding s C.tests) :
    ∀ᵐ z ∂(d.law.map (sample numbers.toEmbedding s)).toMeasure, Consistent C z.2 := by
  have m : MeasurableSet {z : Law.Sample | Consistent C z.2} := by
    simp only [Consistent,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun
        ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd)
  apply (ae_map_iff (sample_measurable _ _).aemeasurable m).mpr
  filter_upwards [d.agreement hm hv,a] with y hy ha
  obtain ⟨Y,_,p⟩ := hy
  have r := Reindex.given_agreement p ha
  exact fun _ _ e => (Reindex.term_eq r r rfl e).1

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
