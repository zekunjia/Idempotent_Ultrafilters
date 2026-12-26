module

public import Idempotent_Ultrafilters.StrongStage

/-!
# Bounding witnesses by least layers

For each input, record the index of the least predecessor layer with
a witness. These indices form an ambient partial function without using
choice. Regularity bounds its range by one ordinal below the limit,
so a single earlier level contains witnesses for every solvable input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.LimitStage

open ForcingName Hierarchy

variable {M : Set V} {K d A : V} (s : LimitStage M K d)

include s

theorem witnesses (ha : A ∈ ZFSet.sUnion d) {R : V → V → Prop}
    (hr : Definable M (fun v : Env 2 => R (v 1) (v 0))) :
    ∃ B ∈ ZFSet.sUnion d, ∀ i ∈ A, (∃ y ∈ ZFSet.sUnion d, R i y) → ∃ y ∈ B, R i y := by
  have h := s.ambient
  have hd := s.layer.mem h
  let P (i T : V) := T ∈ d ∧ ∃ y ∈ T, R i y
  have hp : Definable M (fun v : Env 2 => P (v 1) (v 0)) := by
    unfold P
    apply ((first M 1).mem (Term.param hd)).and
    apply Tower.bex h (first M 1)
    exact hr.reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 2))
  obtain ⟨g,hg,eg⟩ := s.layer.index_graph h
  let Q (i j : V) := ∃ T ∈ d, Least M P i T ∧ ZFSet.pair T j ∈ g
  have hq : Definable M (fun v : Env 2 => Q (v 0) (v 1)) := by
    unfold Q
    apply Tower.bex h (Term.param hd)
    exact ((least_def hp).reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 1))).and
      ((Term.param hg).relation (first M 2) (first M 0).weaken.weaken h)
  obtain ⟨f,hf,ef⟩ := relation_set h (s.part ha) s.limit.mem hq
  have pairs (i j : V) : ZFSet.pair i j ∈ f ↔ i ∈ A ∧ j ∈ K ∧ Q i j := by
    rw [ef]
    constructor
    · rintro ⟨x,hx,y,hy,he,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨hx,hy,he⟩
    · exact fun e => ⟨_,e.1,_,e.2.1,e.2.2,rfl⟩
  have funf : Functional f := by
    intro i j k hj hk
    obtain ⟨_,_,T,_,ht,et⟩ := (pairs i j).mp hj
    obtain ⟨_,_,U,_,hu,eu⟩ := (pairs i k).mp hk
    rw [← ((eg _ _).mp et).2.2,← ((eg _ _).mp eu).2.2,ht.unique h hu]
  obtain ⟨b,hb,bound⟩ := s.limit.bound h (s.part ha) (s.small_member ha) hf funf
  obtain ⟨B,hB,hB',eb⟩ := s.layer.index_onto h (s.index.symm ▸ hb)
  refine ⟨B,s.predecessor hB hB',?_⟩
  rintro i hi ⟨y,hy,e⟩
  obtain ⟨T,ht,ht',hyt⟩ := s.layer.predecessor h hy
  obtain ⟨U,hu⟩ := exists_least (M := M) (x := i) (X := T) (P := P) ⟨ht',ht,y,hyt,e⟩
  have ud := hu.1.2.1
  have uid : layerIndex U ∈ K := s.index ▸ hu.1.1.index_strict h ud
  have below := bound i hi _ uid ((pairs _ _).mpr ⟨hi,uid,U,ud,hu,
    (eg _ _).mpr ⟨ud,hu.1.1,rfl⟩⟩)
  rw [← eb] at below
  have ub := (hu.1.1.index_iff hB' h).mp below
  obtain ⟨z,hz,ez⟩ := hu.1.2.2
  exact ⟨_,hB'.transitive h ub hz,ez⟩

end Idempotent_Ultrafilters.Universe.LimitStage
