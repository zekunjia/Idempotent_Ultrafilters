module

public import Idempotent_Ultrafilters.UniverseFusion

/-! # From serial relation selectors to choice functions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

/-- On the domain containing a family and all its members, require an
edge out of each family element to pick one of its members. At all other
vertices there is no restriction, so a self-loop always works. -/
theorem selection_relation (h : TransitiveZF M) {A B : V} (ha : A ∈ M) (hb : B ∈ M) :
    ∃ R ∈ M, ∀ x ∈ A, ∀ y ∈ A, ZFSet.pair x y ∈ R ↔ (x ∈ B → y ∈ x) := by
  obtain ⟨Z,hz,hbound⟩ := Fusion.bound h ha ha
  have hx := (first M 1).weaken
  have hy := first M 2
  have hp := (((first M 0).weaken.weaken.eq (hx.pair hy h)).and
    ((hx.mem (Term.param hb)).imp (hy.mem hx))).ex.ex
  obtain ⟨R,hr,he⟩ := hp.separate h hz
  refine ⟨R,hr,fun x hxa y hya => ?_⟩
  rw [he,and_iff_right (hbound x hxa y hya)]
  simp only [drop_cons,Fin.cons_zero,ZFSet.pair_inj]
  constructor
  · rintro ⟨u,_,v,_,⟨rfl,rfl⟩,hu⟩
    exact hu
  · exact fun e => ⟨x,h.transitive ha hxa,y,h.transitive ha hya,⟨rfl,rfl⟩,e⟩

theorem RelationChoice.internalChoice (hc : RelationChoice M) (h : TransitiveZF M) :
    InternalChoice M := by
  intro B hb hne
  let A := B ∪ ZFSet.sUnion B
  have ha : A ∈ M := by
    have he := h.unions _ (h.pairing _ hb _ (h.unions _ hb))
    rwa [ZFSet.sUnion_pair] at he
  obtain ⟨R,hr,hR⟩ := selection_relation h ha hb
  have hs : Serial A R := by
    intro x hx
    by_cases hm : x ∈ B
    · obtain ⟨y,hy⟩ := hne x hm
      have hya : y ∈ A := ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_sUnion.mpr ⟨x,hm,hy⟩))
      exact ⟨y,hya,(hR x hx y hya).mpr (fun _ => hy)⟩
    · exact ⟨x,hx,(hR x hx x hx).mpr (fun he => (hm he).elim)⟩
  obtain ⟨g,hg,hf,hsel⟩ := hc A ha R hr hs
  refine ⟨g,hg,hf,?_⟩
  intro x hx
  have hxa : x ∈ A := ZFSet.mem_union.mpr (Or.inl hx)
  obtain ⟨y,hy,he,hxy⟩ := hsel x hxa
  exact ⟨y,(hR x hxa y hy).mp hxy hx,he⟩

theorem internalChoice_iff_relationChoice (h : TransitiveZF M) :
    InternalChoice M ↔ RelationChoice M :=
  ⟨fun hc => hc.relationChoice h,fun hc => hc.internalChoice h⟩

end Idempotent_Ultrafilters.Universe
