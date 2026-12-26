module

public import Idempotent_Ultrafilters.Selective
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Uniqueness of nonconstant limits along a selective ultrafilter

The exclusion of constant presentations is essential. A diagonal thinning
permits a single set to separate the two sequences simultaneously.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped Classical

abbrev UF := Ultrafilter ℕ

def Limits (p r : UF) (f : ℕ → UF) : Prop :=
  ∀ A : Set ℕ, A ∈ r ↔ {n | A ∈ f n} ∈ p

variable {p r : UF} {f g : ℕ → UF}

theorem separate {u v : UF} (h : u ≠ v) : ∃ A : Set ℕ, A ∈ u ∧ Aᶜ ∈ v := by
  by_contra! hn
  apply h
  symm
  apply Ultrafilter.coe_le_coe.mp
  intro A ha
  exact Ultrafilter.compl_notMem_iff.mp (hn A ha)

private theorem pair_split {u v : UF} (hu : u ≠ r) (hv : v ≠ r) (hd : u ≠ v) :
    ∃ A B C : Set ℕ, A ∈ u ∧ B ∈ v ∧ C ∈ r ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨E,he,he'⟩ := separate hu
  obtain ⟨F,hf,hf'⟩ := separate hv
  obtain ⟨T,ht,ht'⟩ := separate hd
  exact ⟨E ∩ T,F ∩ Tᶜ,Eᶜ ∩ Fᶜ,inter_mem he ht,inter_mem hf ht',inter_mem he' hf',
    disjoint_left.mpr fun _ x y => y.2 x.2,disjoint_left.mpr fun _ x y => y.1 x.1,
    disjoint_left.mpr fun _ x y => y.2 x.1⟩

theorem Limits.unique (hf : Limits p r f) (hg : Limits p r g) (hp : IsSelective p)
    (hn : {n | f n ≠ r} ∈ p) (hm : {n | g n ≠ r} ∈ p) :
    {n | f n = g n} ∈ p := by
  by_contra h
  let W := {n | f n ≠ r ∧ g n ≠ r ∧ f n ≠ g n}
  have hw : W ∈ p := inter_mem hn (inter_mem hm (Ultrafilter.compl_mem_iff_notMem.mpr h))
  have aux (n : ℕ) : ∃ A B C : Set ℕ, C ∈ r ∧ (n ∈ W →
      A ∈ f n ∧ B ∈ g n ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) := by
    by_cases e : n ∈ W
    · obtain ⟨A,B,C,ha,hb,hc,et⟩ := pair_split e.1 e.2.1 e.2.2
      exact ⟨A,B,C,hc,fun _ => ⟨ha,hb,et⟩⟩
    · exact ⟨∅,∅,univ,univ_mem,fun en => (e en).elim⟩
  choose A B C hc he using aux
  obtain ⟨H,hH,hd⟩ := hp.diagonal (fun n => {j | C n ∈ f j ∧ C n ∈ g j})
    (fun n => inter_mem ((hf _).mp (hc n)) ((hg _).mp (hc n)))
  let S := H ∩ W
  have hs : S ∈ p := inter_mem hH hw
  let T (i : ℕ) := ⋂ j ∈ S ∩ Iio i, C j
  have ht (i : ℕ) (hi : i ∈ S) : T i ∈ f i ∧ T i ∈ g i := by
    have fin : (S ∩ Iio i).Finite := (finite_Iio i).subset inter_subset_right
    exact ⟨(biInter_mem fin).mpr (fun j hj => (hd j hj.1.1 i hi.1 hj.2).1),
      (biInter_mem fin).mpr (fun j hj => (hd j hj.1.1 i hi.1 hj.2).2)⟩
  let Z := ⋃ i ∈ S, A i ∩ T i
  have hz : Z ∈ r := by
    apply (hf Z).mpr
    apply mem_of_superset hs
    intro i hi
    exact mem_of_superset (inter_mem (he i hi.2).1 (ht i hi).1)
      (fun _ hx => mem_biUnion hi hx)
  obtain ⟨i,hi,hzi⟩ := Ultrafilter.nonempty_of_mem (inter_mem hs ((hg Z).mp hz))
  obtain ⟨x,hx,hb,htx⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem hzi (inter_mem (he i hi.2).2.1 (ht i hi).2))
  obtain ⟨j,hj,ha,hjx⟩ := mem_iUnion₂.mp hx
  rcases lt_trichotomy i j with e | rfl | e
  · exact disjoint_left.mp (he i hi.2).2.2.2.2 hb (mem_iInter₂.mp hjx i ⟨hi,e⟩)
  · exact disjoint_left.mp (he i hi.2).2.2.1 ha hb
  · exact disjoint_left.mp (he j hj.2).2.2.2.1 ha (mem_iInter₂.mp htx j ⟨hj,e⟩)

end Idempotent_Ultrafilters.Selective
