module

public import Idempotent_Ultrafilters.UniverseSequence

/-! # Definable numerical indexing into the universe -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

theorem omegaGraph_of_term (h : TransitiveZF N) {s : ℕ → V}
    (ht : Term N (fun v : Env 1 => s (num (v 0)))) : omegaGraph s ∈ N := by
  obtain ⟨g,hg,he⟩ := ht.graph_mem h h.infinity
  have eq : g = omegaGraph s := by
    apply ZFSet.ext
    intro z
    rw [he,mem_omegaGraph]
    constructor
    · rintro ⟨x,hx,ep⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using ep⟩
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
  exact eq ▸ hg

end Idempotent_Ultrafilters.Universe
