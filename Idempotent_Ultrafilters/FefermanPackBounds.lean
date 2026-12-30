module

public import Idempotent_Ultrafilters.FefermanPackCharts

/-! # Finite bounds for the rows and prescribed columns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open scoped Classical

variable {M : Set V} {G : Set (P rows)} {K : V} {h : TransitiveZF M}
  {π : ℕ × ℕ → ℕ × ℕ} {b : ℕ}

namespace Pack

theorem row_bound {a : V} (f : FiniteV a) : ∃ d : ℕ, ∀ i, alphabet i ∈ a → i < d := by
  have t : {i | alphabet i ∈ a}.Finite := Set.Finite.preimage alphabet_inj.injOn f
  obtain ⟨d,m⟩ := t.bddAbove
  exact ⟨d+1,fun _ e => Nat.lt_succ_of_le (m e)⟩

theorem col_bound (p : P rows) : ∃ l : ℕ, ∀ i j u, bit i j u ∈ (Collapse.decode rows p).val →
    j < l := by
  obtain ⟨l,m⟩ := Block.bound (Collapse.decode rows p)
  exact ⟨l,fun i j u e => m (alphabet i) j (if u then ZFSet.omega else nat i) e⟩

end Pack

end Idempotent_Ultrafilters.Universe.Feferman
