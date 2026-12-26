module

public import Idempotent_Ultrafilters.MassCoordinates
public import Idempotent_Ultrafilters.UniverseReadAt
public import Idempotent_Ultrafilters.SeedCodeUnique

/-! # Strict descent of label ranks in the decoding of rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

theorem rank_leftPart (p : V) : (leftPart p).rank ≤ p.rank := by
  by_cases a : ∃ u : V × V, ZFSet.pair u.1 u.2 = p
  · obtain ⟨⟨x,y⟩,rfl⟩ := a
    rw [leftPart_pair]
    exact (SeedCode.component_lt x y).1.le
  · simp [leftPart,PairProjection.part,a]

theorem rank_readAt (p : V) (i : ℕ) : (readAt p i).rank ≤ p.rank := by
  unfold readAt applyGraph
  split
  · rename_i h
    have sub : checkedGraph p ⊆ p := by
      unfold checkedGraph
      split <;> simp
    exact ((SeedCode.component_lt _ _).2.trans (ZFSet.rank_lt_of_mem (sub h.choose_spec))).le
  · simp

theorem rank_support {t b a : V} {m i : ℕ}
    (h : ZFSet.pair a b ∈ leftPart (readAt (readAt t m) i)) : b.rank < t.rank :=
  ((SeedCode.component_lt _ _).2.trans (ZFSet.rank_lt_of_mem h)).trans_le
    ((rank_leftPart _).trans ((rank_readAt _ _).trans (rank_readAt _ _)))

def earlier (N : Set V) (B a : V) : V :=
  ZFSet.sep (fun z => z ∈ ZFSet.omega ∨ (rightPart z).rank < a.rank) (coords N B)

theorem mem_earlier {B a z : V} :
    z ∈ earlier N B a ↔
    (∃ n, nat n = z) ∨ ∃ g ∈ masks N, ∃ b ∈ B, b.rank < a.rank ∧ z = ZFSet.pair g b := by
  rw [earlier,ZFSet.mem_sep,mem_coords]
  constructor
  · rintro ⟨u|⟨g,hg,b,hb,rfl⟩,h⟩
    · exact Or.inl u
    · rw [rightPart_pair] at h
      exact Or.inr ⟨g,hg,b,hb,h.resolve_left (pair_not_omega _ _),rfl⟩
  · rintro (⟨n,rfl⟩|⟨g,hg,b,hb,l,rfl⟩)
    · exact ⟨Or.inl ⟨n,rfl⟩,Or.inl (nat_mem_omega _)⟩
    · exact ⟨Or.inr ⟨g,hg,b,hb,rfl⟩,Or.inr (by rwa [rightPart_pair])⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
