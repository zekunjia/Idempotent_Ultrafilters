module

public import Idempotent_Ultrafilters.UniverseThin

/-! # Pulling back internal real sets along coded numerical maps -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem preimage_real (h : TransitiveZF M) {f : ℕ → ℕ}
    (hf : omegaGraph (fun i => nat (f i)) ∈ M) {A : Set ℕ} (ha : A ∈ reals M) :
    f ⁻¹' A ∈ reals M := by
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have d := FilterTest.digit (apply_number h hf ((first M 0).num h)) a
  exact (realAbstraction h (fun _ : Env 0 => fun i => f i ∈ A) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe
