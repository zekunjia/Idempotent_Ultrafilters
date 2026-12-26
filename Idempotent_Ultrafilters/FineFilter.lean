module

public import Idempotent_Ultrafilters.FineFilterBase
public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.SetFinite

/-! # Fine ultrafilters on all finite subsets of an arbitrary internal set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fine

open ForcingName

variable {B : Set V} {A F : V}

/-- Transitivity ensures that the internal finite subsets are precisely
all externally finite subsets, not merely those already in the model. -/
theorem finite_subsets (h : TransitiveZF B) (ha : A ∈ B) :
    ∃ F ∈ B, ∀ x, x ∈ F ↔ x ⊆ A ∧ FiniteV x := by
  obtain ⟨P,mp,ep⟩ := h.power _ ha
  obtain ⟨F,mf,ef⟩ := (finiteV_def h (first B 0)).separate h mp
  refine ⟨F,mf,fun x => ?_⟩
  rw [ef,ep]
  exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e =>
    ⟨⟨finiteV_mem h e.2 (fun _ hz => h.transitive ha (e.1 hz)),e.1⟩,e.2⟩⟩

theorem cone_term (h : TransitiveZF B) (mf : F ∈ B) {k} {x : Env k → V}
    (hx : Term B x) :
    Term B (fun v => ZFSet.sep (fun y => x v ⊆ y) F) :=
  WellOrdering.restrictTerm h mf (fun v y => x v ⊆ y)
    (Tower.sub h hx.weaken (first B k))

/-- The upper cones of a nonempty directed family form a basis. -/
theorem cones (h : TransitiveZF B) (mf : F ∈ B) (ne : ∃ x, x ∈ F)
    (dir : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, x ⊆ z ∧ y ⊆ z) :
    ∃ D ∈ B, Basis D ∧ (∀ x ∈ D, x ⊆ F) ∧
      ∀ x ∈ F, ZFSet.sep (fun y => x ⊆ y) F ∈ D := by
  obtain ⟨D,md,ed⟩ := (cone_term h mf (first B 0)).image h mf
  have mem (x) (hx : x ∈ F) : ZFSet.sep (fun y => x ⊆ y) F ∈ D :=
    (ed _).mpr ⟨x,hx,rfl⟩
  obtain ⟨a,ea⟩ := ne
  refine ⟨D,md,⟨⟨_,mem a ea⟩,?_,?_⟩,?_,mem⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (ed t).mp ht
    exact ⟨x,ZFSet.mem_sep.mpr ⟨hx,fun _ e => e⟩⟩
  · intro t ht u hu
    obtain ⟨x,hx,rfl⟩ := (ed t).mp ht
    obtain ⟨y,hy,rfl⟩ := (ed u).mp hu
    obtain ⟨z,hz,xz,yz⟩ := dir _ hx _ hy
    have mono {w : V} (wz : w ⊆ z) :
        ZFSet.sep (fun b => z ⊆ b) F ⊆ ZFSet.sep (fun b => w ⊆ b) F := by
      intro b hb
      obtain ⟨e,zb⟩ := ZFSet.mem_sep.mp hb
      exact ZFSet.mem_sep.mpr ⟨e,fun _ f => zb (wz f)⟩
    exact ⟨_,mem _ hz,mono xz,mono yz⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := (ed t).mp ht
    exact fun _ e => (ZFSet.mem_sep.mp e).1

theorem exists_fine (h : TransitiveZF B) (hc : InternalChoice B) (ha : A ∈ B) :
    ∃ F ∈ B, ∃ U ∈ B, (∀ x, x ∈ F ↔ x ⊆ A ∧ FiniteV x) ∧
      Ultra B F U ∧ ∀ x ∈ F, ZFSet.sep (fun y => x ⊆ y) F ∈ U := by
  obtain ⟨F,mf,ef⟩ := finite_subsets h ha
  have ne : ∅ ∈ F := (ef _).mpr ⟨fun _ e => (ZFSet.notMem_empty _ e).elim,FiniteV.empty⟩
  have dir (x) (hx : x ∈ F) (y) (hy : y ∈ F) : ∃ z ∈ F, x ⊆ z ∧ y ⊆ z := by
    obtain ⟨sx,fx⟩ := (ef x).mp hx
    obtain ⟨sy,fy⟩ := (ef y).mp hy
    exact ⟨x ∪ y,(ef _).mpr ⟨fun _ e => (ZFSet.mem_union.mp e).elim
      (fun t => sx t) (fun t => sy t),fx.union fy⟩,
      fun _ e => ZFSet.mem_union.mpr (Or.inl e),fun _ e => ZFSet.mem_union.mpr (Or.inr e)⟩
  obtain ⟨D,md,d,sd,mem⟩ := cones h mf ⟨_,ne⟩ dir
  obtain ⟨U,mu,du,u⟩ := extend h hc mf md sd d
  exact ⟨F,mf,U,mu,ef,u,fun x hx => du (mem x hx)⟩

end Idempotent_Ultrafilters.Universe.Fine
