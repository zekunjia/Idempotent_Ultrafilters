module

public import Idempotent_Ultrafilters.LambdaFree
public import Idempotent_Ultrafilters.LambdaTruth
public import Idempotent_Ultrafilters.LambdaSound

/-! # Free ultrafilters do not yield simultaneous numerical truth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

/-- An arbitrary closed consequence of the existence of a free functional. -/
def consequence (p : Form []) : Form [] :=
  .all F (.imp (free (.var .zero)) p.wk)

theorem consequence_iff (p : Form []) : (consequence p).holds () ↔ p.holds () := by
  obtain ⟨u,hu⟩ := has_free
  constructor
  · intro h
    exact (p.holds_wk (τ := F) () u).mp (h u hu)
  · exact fun hp v _ => (p.holds_wk (τ := F) () v).mpr hp

/-- Even full induction and numerical choice with inputs of arbitrary
finite type are insufficient. All arithmetic identities of pure terms
are allowed as equations. -/
theorem truth_failure (full : Bool) : ¬ Proof full [] (consequence truth) :=
  fun h => truth_false ((consequence_iff truth).mp (sound h))

theorem free_consistent (full : Bool) :
    ¬ Proof full [free (Γ := [F]) (.var .zero)] .bot := by
  obtain ⟨u,hu⟩ := has_free
  intro d
  exact d.sound ((),u) (Models.cons (fun _ h => (List.not_mem_nil h).elim) hu)

end Idempotent_Ultrafilters.Higher.Lambda
