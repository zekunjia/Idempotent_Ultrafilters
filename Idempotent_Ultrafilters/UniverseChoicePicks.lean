module

public import Idempotent_Ultrafilters.UniverseChoice
public import Idempotent_Ultrafilters.UniverseZorn

/-! # Two equivalent internal choice principles -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem InternalChoice.picks (hc : InternalChoice M) (h : TransitiveZF M) :
    Picks M := by
  intro A hA
  obtain ⟨P,hP,hp⟩ := h.power A hA
  have test := (first M 0).eq (Term.param h.empty)
  obtain ⟨B,hB,hb⟩ := test.neg.separate h hP
  have hne (x) (hx : x ∈ B) : ∃ y, y ∈ x := by
    rcases ZFSet.eq_empty_or_nonempty x with he|he
    · exact ((hb x).mp hx).2 he |>.elim
    exact he
  obtain ⟨f,hf,hu,happ⟩ := hc _ hB hne
  refine ⟨f,hf,hu,?_⟩
  rintro x hx hs ⟨y,hy⟩
  have hnx : x ≠ ∅ := fun e => ZFSet.notMem_empty y (e ▸ hy)
  have hb' := (hb x).mpr ⟨(hp x).mpr ⟨hx,hs⟩,hnx⟩
  obtain ⟨z,hz,hg⟩ := happ x hb'
  rwa [hu.apply_eq hg]

theorem Picks.internalChoice (hc : Picks M) (h : TransitiveZF M) :
    InternalChoice M := by
  intro B hB hne
  obtain ⟨f,hf,hu,happ⟩ := hc _ (h.unions B hB)
  have he : Endomap M (applyGraph f) :=
    fun hx => (Term.param hf).app hx h (fun _ _ => hu)
  obtain ⟨g,hg,hg',he'⟩ := he.graph h hB
  refine ⟨g,hg,hg',fun x hx => ⟨_,?_,he' x hx⟩⟩
  exact happ x (h.transitive hB hx) (fun _ hy => ZFSet.mem_sUnion.mpr ⟨x,hx,hy⟩) (hne x hx)

theorem internalChoice_iff_picks (h : TransitiveZF M) :
    InternalChoice M ↔ Picks M :=
  ⟨fun hc => hc.picks h,fun hc => hc.internalChoice h⟩

theorem Picks.dependentChoice (hc : Picks M) (h : TransitiveZF M) :
    DependentChoice M :=
  (hc.internalChoice h).dependentChoice h

end Idempotent_Ultrafilters.Universe
