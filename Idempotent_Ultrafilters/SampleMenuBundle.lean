module

public import Idempotent_Ultrafilters.UniverseSearchTree
public import Idempotent_Ultrafilters.SampleMenu

/-! # Synchronous packing of three numerical sequences

Each digit contains an entire triple, so a prefix of length n gives
exactly the first n digits of each of the three sequences.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Menu

open ForcingName

variable {M : Set V} {u : ℕ → ℕ}

noncomputable def slot (u : ℕ → ℕ) (k i : ℕ) : ℕ := Track.entry (u i) k

theorem slot_code (h : TransitiveZF M) (hu : MapCode M u) (k : ℕ) :
    MapCode M (slot u k) := by
  have d : Unary M (slot u k) := fun i =>
    Track.entry_def h (apply_number h hu i) (g := fun _ => k) (Term.param (nat_mem_model h k))
  exact d.graph_mem h

theorem slot_term (h : TransitiveZF M) {l : ℕ} {a i : Env l → ℕ}
    (ha : Number M a) (hi : Number M i) (k : ℕ) :
    Number M fun v => slot (Track.entry (a v)) k (i v) :=
  Track.entry_def h (Track.entry_def h ha hi) (g := fun _ => k) (Term.param (nat_mem_model h k))

theorem pack_slots (s t f : ℕ → ℕ) :
    ∃ u, slot u 0 = s ∧ slot u 1 = t ∧ slot u 2 = f := by
  let row (i j : ℕ) := if j = 0 then s i else if j = 1 then t i else f i
  choose u _ eu using fun i => Track.node_exists (row i) 3
  exact ⟨u,funext fun i => eu i 0 (by decide),funext fun i => eu i 1 (by decide),
    funext fun i => eu i 2 (by decide)⟩

end Idempotent_Ultrafilters.Universe.Sample.Menu
