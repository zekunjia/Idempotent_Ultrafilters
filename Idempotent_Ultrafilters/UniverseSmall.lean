module

public import Idempotent_Ultrafilters.UniverseTransitive
public import Idempotent_Ultrafilters.UniverseLayers

/-! # Internally enumerable sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- A partial functional graph in the model whose natural-number
arguments return all members of A. Extra outputs are allowed. -/
def SmallSet (M : Set V) (A : V) :=
  ∃ f ∈ M, Functional f ∧ ∀ a ∈ A, ∃ n : ℕ, ZFSet.pair (nat n) a ∈ f

variable {M : Set V}

theorem functional_def (h : TransitiveZF M) {k : ℕ} {f : Env k → V} (hf : Term M f) :
    Definable M (fun v => Functional (f v)) := by
  have hd : Definable M (fun v => ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M,
      ZFSet.pair x y ∈ f v → ZFSet.pair x z ∈ f v → y = z) := by
    apply Hierarchy.allValue
    apply Hierarchy.allValue
    apply Hierarchy.allValue
    have x := (first M k).weaken.weaken
    have y := (first M (k+1)).weaken
    have z := first M (k+2)
    have t := hf.weaken.weaken.weaken
    exact (t.relation x y h).imp ((t.relation x z h).imp (y.eq z))
  apply hd.congr
  intro v hv
  constructor
  · intro he x y z hxy hxz
    have hm := hf.closed v hv
    obtain ⟨hx,hy⟩ := descend_pair h hm hxy
    exact he x hx y hy z (descend_pair h hm hxz).2 hxy hxz
  · exact fun he _ _ _ _ _ _ hxy hxz => he hxy hxz

theorem small_def (h : TransitiveZF M) {k : ℕ} {a : Env k → V} (ha : Term M a) :
    Definable M fun v => SmallSet M (a v) := by
  unfold SmallSet
  apply Hierarchy.exValue
  have f := first M k
  apply (functional_def h f).and
  apply Tower.ball h ha.weaken
  apply exNat h
  exact f.weaken.weaken.relation ((first M (k+2)).num h) (first M (k+1)).weaken h

theorem SmallSet.empty (h : TransitiveZF M) : SmallSet M ∅ :=
  ⟨∅,h.empty,fun _ _ _ e => (ZFSet.notMem_empty _ e).elim,
    fun _ e => (ZFSet.notMem_empty _ e).elim⟩

theorem SmallSet.insert (h : TransitiveZF M) {A a : V} (hA : SmallSet M A) (ha : a ∈ M) :
    SmallSet M (insert a A) := by
  obtain ⟨f,hf,hu,he⟩ := hA
  have n := (first M 0).num h
  have t := (Number.succ n h).pair ((Term.param hf).app n h (fun _ _ => hu)) h
  obtain ⟨g,hg,hg'⟩ := t.image h h.infinity
  have pair (x y : V) : ZFSet.pair x y ∈ g ↔
      ∃ i, nat (i+1) = x ∧ applyGraph f (nat i) = y := by
    rw [hg']
    simp only [ZFSet.pair_inj]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hz
      exact ⟨i,by simpa only [num_nat] using e⟩
    · rintro ⟨i,e⟩
      exact ⟨_,nat_mem_omega i,by simpa only [num_nat] using e⟩
  refine ⟨_,insert_mem h (ordered_mem h (nat_mem_model h 0) ha) hg,?_,?_⟩
  · intro x y z hy hz
    simp only [ZFSet.mem_insert_iff,ZFSet.pair_inj,pair] at hy hz
    rcases hy with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
    · rcases hz with ⟨_,e⟩|⟨j,hj,_⟩
      · exact e.symm
      · exact (Nat.succ_ne_zero _ (nat_inj hj)).elim
    · rcases hz with ⟨e,_⟩|⟨j,hj,hz⟩
      · exact (Nat.succ_ne_zero _ (nat_inj e)).elim
      obtain rfl := Nat.succ.inj (nat_inj hj)
      exact hz
  · intro b hb
    rcases ZFSet.mem_insert_iff.mp hb with rfl|hb
    · exact ⟨0,ZFSet.mem_insert _ _⟩
    obtain ⟨i,hi⟩ := he b hb
    exact ⟨i+1,ZFSet.mem_insert_of_mem _ ((pair _ _).mpr ⟨i,rfl,hu.apply_eq hi⟩)⟩

end Idempotent_Ultrafilters.Universe
