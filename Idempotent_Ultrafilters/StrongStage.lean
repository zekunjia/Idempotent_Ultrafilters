module

public import Idempotent_Ultrafilters.StrongRegular
public import Idempotent_Ultrafilters.LayerIndex

/-!
# Elementary closure of the union below a regular limit

A certified layer contains every ambient subset of each of its elements.
At a limit index, the predecessors of the layer are themselves in its
union. These facts give the elementary set operations, including the
entire ambient power set of every element.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy

variable {M : Set V} {K d A B T : V}

theorem Hierarchy.Layer.subsets (ht : Layer M T) (h : TransitiveZF M)
    (ha : A ∈ T) (hb : B ∈ M) (hba : B ⊆ A) : B ∈ T := by
  have rule := ht.rule_of_predecessors h (D := T) (fun _ hx _ => hx)
  exact (rule B hb).mpr fun x hx he => ⟨A,h.transitive (ht.mem h) ha,ha,ha,hba he⟩

/-- A certified level with limit height and small predecessor levels. -/
structure LimitStage (M : Set V) (K d : V) : Prop where
  limit : StrongLimit M K
  ambient : TransitiveZF M
  layer : Layer M d
  index : layerIndex d = K
  small : ∀ T ∈ d, Layer M T → BelowSize M K T

namespace LimitStage

variable (s : LimitStage M K d)

include s

theorem inside : ZFSet.sUnion d ∈ M := s.ambient.unions _ (s.layer.mem s.ambient)

theorem part (ha : A ∈ ZFSet.sUnion d) : A ∈ M := s.ambient.transitive s.inside ha

theorem ordinals (a : V) : a ∈ K ↔ a ∈ ZFSet.sUnion d ∧ a.IsOrdinal := by
  rw [← s.index]
  exact mem_ordinalPart

theorem predecessor (ht : T ∈ d) (hl : Layer M T) : T ∈ ZFSet.sUnion d := by
  have hi := hl.index_strict s.ambient ht
  rw [s.index] at hi
  obtain ⟨b,hb,hb'⟩ := s.limit.larger s.ambient hi
  rw [← s.index] at hb
  obtain ⟨U,hu,hu',rfl⟩ := s.layer.index_onto s.ambient hb
  exact ZFSet.mem_sUnion.mpr ⟨U,hu,(hl.index_iff hu' s.ambient).mp hb'⟩

theorem small_member (ha : A ∈ ZFSet.sUnion d) : BelowSize M K A := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  obtain ⟨a,hk,f,hf,hf',e⟩ := s.small _ hu hu'
  exact ⟨a,hk,f,hf,hf',fun x hx => e x (hu'.transitive s.ambient hau hx)⟩

theorem transitive (ha : A ∈ ZFSet.sUnion d) (hb : B ∈ A) : B ∈ ZFSet.sUnion d := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  exact ZFSet.mem_sUnion.mpr ⟨U,hu,hu'.transitive s.ambient hau hb⟩

theorem subsets (ha : A ∈ ZFSet.sUnion d) (hb : B ∈ M) (hba : B ⊆ A) :
    B ∈ ZFSet.sUnion d := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  exact ZFSet.mem_sUnion.mpr ⟨U,hu,hu'.subsets s.ambient hau hb hba⟩

theorem common (ha : A ∈ ZFSet.sUnion d) (hb : B ∈ ZFSet.sUnion d) :
    ∃ U ∈ ZFSet.sUnion d, A ∈ U ∧ B ∈ U := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  obtain ⟨Y,hy,hy',hby⟩ := s.layer.predecessor s.ambient hb
  rcases hu'.compare hy' s.ambient with e|rfl|e
  · exact ⟨_,s.predecessor hy hy',hy'.transitive s.ambient e hau,hby⟩
  · exact ⟨_,s.predecessor hu hu',hau,hby⟩
  · exact ⟨_,s.predecessor hu hu',hau,hu'.transitive s.ambient e hby⟩

theorem pairing (ha : A ∈ ZFSet.sUnion d) (hb : B ∈ ZFSet.sUnion d) :
    ({A,B} : V) ∈ ZFSet.sUnion d := by
  obtain ⟨U,hu,ha',hb'⟩ := s.common ha hb
  apply s.subsets hu (s.ambient.pairing _ (s.part ha) _ (s.part hb))
  intro x hx
  rcases ZFSet.mem_pair.mp hx with rfl|rfl
  · exact ha'
  · exact hb'

theorem unions (ha : A ∈ ZFSet.sUnion d) : ZFSet.sUnion A ∈ ZFSet.sUnion d := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  apply s.subsets (s.predecessor hu hu') (s.ambient.unions _ (s.part ha))
  intro x hx
  obtain ⟨a,ha',hxa⟩ := ZFSet.mem_sUnion.mp hx
  exact hu'.transitive s.ambient (hu'.transitive s.ambient hau ha') hxa

theorem power (ha : A ∈ ZFSet.sUnion d) :
    ∃ t ∈ ZFSet.sUnion d, ∀ y, y ∈ t ↔ y ∈ ZFSet.sUnion d ∧ y ⊆ A := by
  obtain ⟨U,hu,hu',hau⟩ := s.layer.predecessor s.ambient ha
  obtain ⟨t,ht,e⟩ := s.ambient.power _ (s.part ha)
  have sub : t ⊆ U := by
    intro x hx
    obtain ⟨hm,hs⟩ := (e _).mp hx
    exact hu'.subsets s.ambient hau hm hs
  refine ⟨t,s.subsets (s.predecessor hu hu') ht sub,fun y => (e y).trans ?_⟩
  exact ⟨fun a => ⟨s.subsets ha a.1 a.2,a.2⟩,fun a => ⟨s.part a.1,a.2⟩⟩

end LimitStage
end Idempotent_Ultrafilters.Universe
