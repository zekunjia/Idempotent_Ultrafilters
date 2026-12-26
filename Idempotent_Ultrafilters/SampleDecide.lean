module

public import Idempotent_Ultrafilters.SampleValue
public import Idempotent_Ultrafilters.ComparePairReader
public import Idempotent_Ultrafilters.CompareIntermediateTrace

/-! # Ground sets of conditions deciding an intermediate truth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

namespace Site

variable {I : Type} [Preorder I] (S : Site N I)

/-- One ground set of labels per truth value, uniform in all generics. -/
theorem sign_sets (h : TransitiveZF N) (φ : Formula 3)
    {K x u : V} (hk : K ∈ N) (hx : x ∈ N) (hu : u ∈ N) :
    ∃ L : Bool → V, (∀ b, L b ∈ N) ∧ ∀ H, S.GroundGeneric H → ∀ b,
      (∃ p ∈ H, S.code p ∈ L b) ↔
      (φ.sat (S.ext H) (Fin.cons (S.value H u) (args K x)) ↔ b = true) := by
  let c (i : Fin 2) := S.standard (args K x i)
  have he : ∀ i, c i ∈ N := fun i => S.standard_mem h
    (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i)
  have ec := Definable.cons_mem hu he
  let pol (b : Bool) := if b then φ else φ.neg
  have d (b : Bool) : Definable N fun v : Env 1 =>
      S.evaluate (pol b) (Fin.cons u c) (v 0) :=
    S.evaluate_def h (pol b) (a := fun _ => Fin.cons u c) (first N 0)
      (fun i => Term.param (ec i))
  choose L ml el using fun b => (d b).separate h S.inside
  refine ⟨L,ml,fun H hh b => ?_⟩
  have t := S.truth_cons (S.atoms h) hh.1 (S.meets h hh) (pol b) he
    (fun i => S.standard_value hh.1.inhabited (args K x i)) hu
  refine Iff.trans ?_ (t.symm.trans ?_)
  · exact exists_congr fun p => and_congr_right fun _ =>
      (el b _).trans (and_iff_right (S.point p))
  · cases b <;> simp [pol,Formula.sat]

end Site

end Idempotent_Ultrafilters.Universe
