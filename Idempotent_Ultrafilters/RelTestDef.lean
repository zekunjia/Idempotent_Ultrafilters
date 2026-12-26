module

public import Idempotent_Ultrafilters.RelTests

/-! # Uniform recognition of finitary tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open FilterTest

theorem finitary_def (h : TransitiveZF M) {k : ℕ} {x : Env k → V} (hx : Term M x) :
    Definable M fun v => Finitary M (members (x v)) := by
  unfold Finitary
  apply exNat h
  apply forallReal h
  apply forallReal h
  have a := (first M (k+1)).weaken.toReal h
  have b := (first M (k+2)).toReal h
  apply Definable.imp _ ((a.mem hx.weaken.weaken.weaken).iff (b.mem hx.weaken.weaken.weaken))
  apply allNat h
  have n := (first M (k+3)).num h
  have l := ((first M k).num h).lift.lift.lift
  exact ((n.mem l).congr fun _ _ => nat_mem).imp
    ((digit n a.weaken).iff (digit n b.weaken))

theorem Seq.internal (hf : Seq M f) (h : TransitiveZF M) (n : ℕ) : family (f n) ∈ M :=
  (hf.term h (a := fun _ : Env 0 => n) (Term.param (nat_mem_model h n))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Seq.total (hf : Seq M f) (h : TransitiveZF M) (n : ℕ) : f n ⊆ reals M :=
  domain h (hf.internal h n)

end Idempotent_Ultrafilters.Universe.Rel
