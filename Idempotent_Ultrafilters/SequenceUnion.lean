module

public import Idempotent_Ultrafilters.SequenceSite
public import Idempotent_Ultrafilters.RawClosed
public import Idempotent_Ultrafilters.RawPathCode

/-! # Unions of directed systems of sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M : Set V} {A : V} {ι : Type}

noncomputable def lengthOf (s : ι → P M A) :=
  ZFSet.sUnion (ZFSet.range fun i => (s i).length)

noncomputable def graphOf (s : ι → P M A) :=
  ZFSet.sUnion (ZFSet.range fun i => (s i).graph)

variable {s : ι → P M A} {z : V}

theorem mem_length : z ∈ lengthOf s ↔ ∃ i, z ∈ (s i).length := by
  simp only [lengthOf,ZFSet.mem_sUnion,ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨i,e⟩,h⟩ => ⟨i,e.symm ▸ h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩

theorem mem_graph : z ∈ graphOf s ↔ ∃ i, z ∈ (s i).graph := by
  simp only [graphOf,ZFSet.mem_sUnion,ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨i,e⟩,h⟩ => ⟨i,e.symm ▸ h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩

theorem length_ordinal (h : TransitiveZF M) (ma : A ∈ M) (s : ι → P M A) :
    (lengthOf s).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x ex y ey
    obtain ⟨i,ei⟩ := mem_length.mp ex
    exact mem_length.mpr ⟨i,((s i).valid h ma).ord.subset_of_mem ei ey⟩
  · intro x ex
    obtain ⟨i,ei⟩ := mem_length.mp ex
    exact ((s i).valid h ma).ord.mem ei

theorem graph_func (h : TransitiveZF M) (ma : A ∈ M)
    (dir : ∀ i j, ∃ k, s k ≤ s i ∧ s k ≤ s j) : Functional (graphOf s) := by
  intro x y z hy hz
  obtain ⟨i,ei⟩ := mem_graph.mp hy
  obtain ⟨j,ej⟩ := mem_graph.mp hz
  obtain ⟨k,ki,kj⟩ := dir i j
  exact ((s k).valid h ma).func (P.le_iff.mp ki ei) (P.le_iff.mp kj ej)

theorem graph_sub (h : TransitiveZF M) (ma : A ∈ M) (s : ι → P M A) :
    graphOf s ⊆ ZFSet.prod (lengthOf s) A := by
  intro z hz
  obtain ⟨i,ei⟩ := mem_graph.mp hz
  obtain ⟨a,ea,x,ex,rfl⟩ := ZFSet.mem_prod.mp (((s i).valid h ma).sub ei)
  exact ZFSet.pair_mem_prod.mpr ⟨mem_length.mpr ⟨i,ea⟩,ex⟩

theorem graph_total (h : TransitiveZF M) (ma : A ∈ M) (s : ι → P M A) :
    ∀ a ∈ lengthOf s, ∃ x ∈ A, ZFSet.pair a x ∈ graphOf s := by
  intro a ea
  obtain ⟨i,ei⟩ := mem_length.mp ea
  obtain ⟨x,ex,e⟩ := ((s i).valid h ma).total a ei
  exact ⟨x,ex,mem_graph.mpr ⟨i,e⟩⟩

/-- The graph union witnesses closure even when conditions have repeated
values. Only the sequence of domains needs a countable union argument. -/
theorem closed (h : TransitiveZF M) (hc : DependentChoice M) (ma : A ∈ M) :
    (site h ma).Closed := by
  intro s ms down
  have md := Site.map_omega h ms (F := leftPart) (fun t => t.leftPart h)
  have mf := Site.map_omega h ms (F := rightPart) (fun t => t.rightPart h)
  have sm : SmallSet M (lengthOf s) :=
    SmallSet.union h hc md fun i => ((s i).valid h ma).small
  have dir : ∀ i j, ∃ k, s k ≤ s i ∧ s k ≤ s j := by
    have anti : Antitone s := antitone_nat_of_succ_le down
    exact fun i j => ⟨max i j,anti (le_max_left _ _),anti (le_max_right _ _)⟩
  have valid : Valid M A (lengthOf s) (graphOf s) :=
    ⟨length_ordinal h ma s,sm,graph_func h ma dir,graph_sub h ma s,graph_total h ma s⟩
  obtain ⟨p,_,ep⟩ := P.realize h ma (h.unions _ (Fusion.range_mem h md))
    (h.unions _ (Fusion.range_mem h mf)) valid
  refine ⟨p,fun i => ?_⟩
  rw [P.le_iff,ep]
  exact fun _ e => mem_graph.mpr ⟨i,e⟩

end Idempotent_Ultrafilters.Universe.SequenceSite
