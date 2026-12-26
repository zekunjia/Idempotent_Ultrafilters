module

public import Idempotent_Ultrafilters.InaccessibleCut

/-!
# Small sets of collapse data below an inaccessible cut

The inner domain contains each ambient subset of an inner set: use the
partial identity graph and then separate its domain. In particular its
internal power set is already the whole ambient power set. The set of
finite collapse conditions on an inner row set is absolute as well.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InaccessibleCut

open ForcingName

variable {M D : Set V} {K : V}

theorem subsets (e : InaccessibleCut M D K) (h : TransitiveZF M)
    {A B : V} (ha : A ∈ D) (hb : B ∈ M) (hs : B ⊆ A) : B ∈ D := by
  obtain ⟨f,hf,he⟩ := (first M 0).graph_mem h hb
  have graph (x y : V) : ZFSet.pair x y ∈ f ↔ x ∈ B ∧ x = y := by
    rw [he]
    constructor
    · rintro ⟨b,hm,eq⟩
      obtain ⟨rfl,ey⟩ := ZFSet.pair_inj.mp eq
      exact ⟨hm,ey⟩
    · exact fun ⟨hm,ey⟩ => ⟨_,hm,ZFSet.pair_inj.mpr ⟨rfl,ey⟩⟩
  have func : Functional f :=
    fun _ _ _ h₁ h₂ => ((graph _ _).mp h₁).2.symm.trans ((graph _ _).mp h₂).2
  have inside : f ∈ D := by
    apply e.closed _ ha _ hf func
    intro z hz
    obtain ⟨x,hx,eq⟩ := (he z).mp hz
    exact ⟨x,hs hx,x,e.core.transitive ha (hs hx),eq.symm⟩
  have t := (Term.param inside).relation (first D 0) (first D 0) e.core
  obtain ⟨C,hc,ec⟩ := t.separate e.core ha
  have eq : C = B := by
    ext x
    rw [ec,graph]
    exact ⟨fun z => z.2.1,fun z => ⟨hs z,z,rfl⟩⟩
  rwa [← eq]

theorem power (e : InaccessibleCut M D K) (h : TransitiveZF M)
    {A : V} (ha : A ∈ D) :
    ∃ B ∈ D, ∀ x, x ∈ B ↔ x ∈ M ∧ x ⊆ A := by
  obtain ⟨B,hb,he⟩ := e.core.power A ha
  refine ⟨B,hb,fun x => (he x).trans ?_⟩
  exact ⟨fun u => ⟨e.part u.1,u.2⟩,fun u => ⟨e.subsets h ha u.1 u.2,u.2⟩⟩

theorem carrier (e : InaccessibleCut M D K) (h : TransitiveZF M)
    {a : V} (ha : a ∈ K) : (Collapse.site h (h.transitive e.height ha)).carrier ∈ D := by
  let innerSite := Collapse.site e.core ((e.ordinals a).mp ha).1
  let outerSite := Collapse.site h (h.transitive e.height ha)
  have eq : outerSite.carrier = innerSite.carrier := by
    ext z
    rw [outerSite.elements,innerSite.elements]
    rfl
  exact eq.symm ▸ innerSite.inside

theorem cross (e : InaccessibleCut M D K) (_h : TransitiveZF M)
    {A B : V} (ha : A ∈ D) (hb : B ∈ D) :
    ∃ C ∈ D, ∀ t, t ∈ C ↔ ∃ x ∈ A, ∃ y ∈ B, ZFSet.pair x y = t :=
  cross_mem e.core ha hb

end Idempotent_Ultrafilters.Universe.InaccessibleCut
