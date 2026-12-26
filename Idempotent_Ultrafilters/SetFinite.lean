module

public import Idempotent_Ultrafilters.UniverseSmall
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Absolute finiteness for transitive models

Every externally finite collection of members of the model is internal.
Finiteness is detected by a functional graph whose arguments in a finite
ordinal cover the set. Such a graph can be constructed by finite insertion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {x y : V}

def FiniteV (x : V) : Prop := {z | z ∈ x}.Finite

theorem FiniteV.empty : FiniteV ∅ := by simp [FiniteV]

theorem FiniteV.insert (hf : FiniteV x) (a : V) : FiniteV (insert a x) := by
  have e : {z | z ∈ Insert.insert a x} = Insert.insert a {z | z ∈ x} := by ext; simp
  rw [FiniteV,e]
  exact Set.Finite.insert _ hf

theorem FiniteV.union (hx : FiniteV x) (hy : FiniteV y) : FiniteV (x ∪ y) := by
  have e : {z | z ∈ x ∪ y} = {z | z ∈ x} ∪ {z | z ∈ y} := by ext; simp
  rw [FiniteV,e]
  exact Set.Finite.union hx hy

theorem FiniteV.subset (hf : FiniteV x) (e : y ⊆ x) : FiniteV y :=
  Set.Finite.subset hf fun _ hz => e hz

theorem finite_collection (h : TransitiveZF M) {A : Set V} (hf : A.Finite)
    (hs : A ⊆ M) : ∃ t ∈ M, ∀ z, z ∈ t ↔ z ∈ A := by
  induction A, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅,h.empty,by simp⟩
  | @insert a B _ _ ih =>
    obtain ⟨t,ht,he⟩ := ih fun _ hb => hs (Or.inr hb)
    exact ⟨_,insert_mem h (hs (Or.inl rfl)) ht,fun z => by rw [ZFSet.mem_insert_iff,he,mem_insert_iff]⟩

theorem finiteV_mem (h : TransitiveZF M) (hf : FiniteV x) (hs : ∀ z ∈ x, z ∈ M) :
    x ∈ M := by
  obtain ⟨t,ht,he⟩ := finite_collection h hf (fun z hz => hs z hz)
  have e : t = x := ZFSet.ext he
  exact e ▸ ht

def FiniteCode (M : Set V) (x : V) :=
  ∃ n : ℕ, ∃ f ∈ M, Functional f ∧ ∀ z ∈ x, ∃ i ∈ nat n, ZFSet.pair i z ∈ f

theorem finiteV_iff (h : TransitiveZF M) (hx : x ∈ M) : FiniteV x ↔ FiniteCode M x := by
  constructor
  · intro hf
    obtain ⟨n,u,_,hu⟩ := Set.Finite.fin_param hf
    let g (i : Fin n) := ZFSet.pair (nat i.val) (u i)
    have hm : range g ⊆ M := by
      rintro _ ⟨i,rfl⟩
      have he : u i ∈ x := by
        change u i ∈ {z | z ∈ x}
        rw [← hu]
        exact ⟨i,rfl⟩
      exact ordered_mem h (nat_mem_model h _) (h.transitive hx he)
    obtain ⟨f,hf',he⟩ := finite_collection h (finite_range g) hm
    refine ⟨n,f,hf',?_,?_⟩
    · intro a b c e e'
      obtain ⟨i,hi⟩ := (he _).mp e
      obtain ⟨j,hj⟩ := (he _).mp e'
      obtain ⟨ei,bi⟩ := ZFSet.pair_inj.mp hi
      obtain ⟨ej,cj⟩ := ZFSet.pair_inj.mp hj
      have eq : i = j := Fin.ext (nat_inj (ei.trans ej.symm))
      exact bi.symm.trans ((congrArg u eq).trans cj)
    · intro z hz
      have e : z ∈ range u := by rw [hu]; exact hz
      obtain ⟨i,rfl⟩ := e
      exact ⟨_,nat_mem.mpr i.isLt,(he _).mpr ⟨i,rfl⟩⟩
  · rintro ⟨n,f,_,hu,he⟩
    apply (finite_range (fun i : Fin n => applyGraph f (nat i.val))).subset
    intro z hz
    obtain ⟨j,hj,hm⟩ := he z hz
    obtain ⟨i,hi,rfl⟩ := mem_nat_iff.mp hj
    exact ⟨⟨i,hi⟩,hu.apply_eq hm⟩

theorem finiteV_def (h : TransitiveZF M) {k : ℕ} {a : Env k → V} (ha : Term M a) :
    Definable M (fun v => FiniteV (a v)) := by
  have hd : Definable M (fun v => FiniteCode M (a v)) := by
    unfold FiniteCode
    apply exNat h
    apply Hierarchy.exValue
    have f := first M (k+1)
    apply (functional_def h f).and
    apply Tower.ball h ha.weaken.weaken
    apply Tower.bex h ((first M k).num h).weaken.weaken
    exact f.weaken.weaken.relation (first M (k+3)) (first M (k+2)).weaken h
  exact hd.congr fun v hv => (finiteV_iff h (ha.closed v hv)).symm

end Idempotent_Ultrafilters.Universe
