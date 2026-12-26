module

public import Idempotent_Ultrafilters.SampleMenuSolutions
public import Idempotent_Ultrafilters.UniverseTrackLift

/-! # Internal markings on a sequence of requests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open ForcingName Set

variable {M N : Set V}

open Track
open scoped Classical

variable {U : V} {s : ℕ → V} {A : Set ℕ}

theorem marks_mem (h : TransitiveZF M) (hu : U ∈ M) (hs : omegaGraph s ∈ M) :
    {i | s i ∈ U} ∈ reals M := by
  exact (realAbstraction h (fun _ : Env 0 => fun i => s i ∈ U)
    ((Diagonal.term h hs ((first M 0).num h)).mem (Term.param hu))).closed
      Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def mark (s : ℕ → V) (A : Set ℕ) (i : ℕ) :=
  ZFSet.pair (s i) (nat (if i ∈ A then 1 else 0))

theorem mark_mem (h : TransitiveZF M) (hs : omegaGraph s ∈ M) (ha : A ∈ reals M) :
    omegaGraph (mark s A) ∈ M := by
  have i := (first M 0).num h
  apply omegaGraph_of_term h
  apply (Diagonal.term h hs i).pair _ h
  apply Term.of_graph (fun v _ => nat_mem_model h _)
  have d := FilterTest.digit (A := fun _ => A) i.lift (Term.param ha)
  apply ((d.and ((first M 1).eq (Term.param (nat_mem_model h 1)))).or
    (d.neg.and ((first M 1).eq (Term.param (nat_mem_model h 0))))).congr
  intro v _
  change _ ↔ v 0 = nat (if num (drop v 0) ∈ A then 1 else 0)
  by_cases e : num (drop v 0) ∈ A <;> simp [e]

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
