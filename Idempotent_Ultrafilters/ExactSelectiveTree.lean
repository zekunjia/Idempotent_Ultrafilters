module

public import Idempotent_Ultrafilters.AlmostOrder
public import Idempotent_Ultrafilters.DisjointLimit
public import Idempotent_Ultrafilters.SelectiveTransfer

/-! # Relative open sets and trees of disjoint ultrafilter limits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter

variable {p : UF}

/-- Infinite subsets with the subspace topology inherited from Cantor space. -/
abbrev InfiniteBits := {x : Bits // (supp x).Infinite}

/-- An open family containing the ultrafilter contains all infinite subsets of a member. -/
theorem IsSelective.open_cube (hp : IsSelective p) {O : Set InfiniteBits} (ho : IsOpen O)
    (contains : ∀ x : InfiniteBits, supp x.val ∈ p → x ∈ O) :
    ∃ H ∈ p, ∀ x : InfiniteBits, supp x.val ⊆ H → x ∈ O := by
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ho
  have closed : IsClosed {z : Bits × Witness | z.1 ∉ U} :=
    hu.isClosed_compl.preimage continuous_fst
  obtain ⟨H,hh,small⟩ := hp.transfer closed (fun x _ bad hx =>
    bad (contains ⟨x,Forcing.infinite_mem hp.1 hx⟩ hx))
  refine ⟨H,hh,fun x sub => ?_⟩
  by_contra bad
  exact x.property (small x.val (fun _ => 0) bad sub)

/-- A tree of ultrafilters with disjoint supports at every split. Labels outside
the tree are immaterial: only the successors indexed by the large set are used. -/
structure DisjointLimitTree (p : UF) where
  nodes : Set (List ℕ)
  root : [] ∈ nodes
  init : ∀ s n, s ++ [n] ∈ nodes → s ∈ nodes
  v : List ℕ → UF
  D : List ℕ → Set ℕ
  L : List ℕ → Set ℕ
  base : D [] = univ
  support : ∀ s ∈ nodes, D s ∈ v s
  large : ∀ s ∈ nodes, L s ∈ p
  children : ∀ s ∈ nodes, ∀ i, s ++ [i] ∈ nodes ↔ i ∈ L s
  nested : ∀ s ∈ nodes, ∀ i ∈ L s, D (s ++ [i]) ⊆ D s
  separate : ∀ s ∈ nodes, (L s).Pairwise (fun i j => Disjoint (D (s ++ [i])) (D (s ++ [j])))
  limit : ∀ s ∈ nodes, ∀ A : Set ℕ, A ∈ v s ↔ {i ∈ L s | A ∈ v (s ++ [i])} ∈ p

/-- The labels of the tree form a class closed under repeated disjoint splitting. -/
theorem DisjointLimitTree.splits (T : DisjointLimitTree p) :
    ∀ u ∈ T.v '' T.nodes, Splits p (T.v '' T.nodes) u := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨fun i => T.v (s ++ [i]),fun i => T.D (s ++ [i]),T.L s,T.large s hs,
    fun A => ?_,fun i hi => ?_,T.separate s hs⟩
  · rw [T.limit s hs A]
    exact ⟨fun h => mem_of_superset h fun _ hi => hi.2,
      fun h => inter_mem (T.large s hs) h⟩
  · have child := (T.children s hs i).mpr hi
    exact ⟨⟨_,child,rfl⟩,T.support _ child⟩

/-- Every limit-tree test reduces continuously to membership at the root,
but even a nonmonotone limit tree cannot compute that membership test. -/
theorem DisjointLimitTree.diagonal (T : DisjointLimitTree p) (hp : Free p) :
    (∀ t : Tree ℕ, ∃ F : Bits → Bits, Continuous F ∧
      ∀ x, t.eval p x ↔ supp (F x) ∈ T.v []) ∧
    ¬ ∃ t : Tree ℕ, ∀ x, t.eval p x ↔ supp x ∈ T.v [] := by
  have root : T.v [] ∈ T.v '' T.nodes := ⟨[],T.root,rfl⟩
  exact ⟨fun t => simulate T.splits t root,
    fun ⟨t,ht⟩ => no_simulation hp T.splits root t ht⟩

end Idempotent_Ultrafilters.Selective
