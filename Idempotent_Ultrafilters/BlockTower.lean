module

public import Idempotent_Ultrafilters.BlockSelect
public import Idempotent_Ultrafilters.BlockCompact
public import Mathlib.Data.Set.Countable

/-!
# An ultrafilter with a finite-sums base from a short well-ordering

The index order is arbitrary, provided that it is well-ordered, every
proper initial segment is countable, and it enumerates all subsets of ℕ.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

open Set Filter
open scoped Classical

theorem Refines.refl (x : ℕ → ℕ) : Refines x x := fun k => ⟨k,Subset.rfl⟩

theorem refine_family {ι : Type} [Countable ι] {x : ι → ℕ → ℕ}
    (hb : ∀ i, Block (x i))
    (hd : ∀ i j, ∃ k, Refines (x k) (x i) ∧ Refines (x k) (x j))
    (A : Set ℕ) :
    ∃ y, Block y ∧ (FS y 0 ⊆ A ∨ FS y 0 ⊆ Aᶜ) ∧ ∀ i, Refines y (x i) := by
  obtain ⟨U,hf,hi,hu⟩ := common hb hd
  let B := if A ∈ U then A else Aᶜ
  have hB : B ∈ U := by
    unfold B
    split
    · assumption
    · exact Ultrafilter.compl_mem_iff_notMem.mpr ‹A ∉ U›
  let test := fun p : ι × ℕ => FS (x p.1) p.2
  obtain ⟨f,hf'⟩ := ((countable_range test).insert B).exists_eq_range (insert_nonempty _ _)
  have hlarge (n : ℕ) : f n ∈ U := by
    have hm : f n ∈ insert B (range test) := hf'.symm ▸ mem_range_self n
    rcases hm with he | ⟨p,hp⟩
    · rw [he]
      exact hB
    · rw [← hp]
      exact hu p.1 p.2
  obtain ⟨y,hy,hs⟩ := select hf hi (fun n => B ∩ f n) (fun n => inter_mem hB (hlarge n))
  refine ⟨y,hy,?_,fun i k => ?_⟩
  · have sub : FS y 0 ⊆ B := (hs 0).trans inter_subset_left
    unfold B at sub
    split at sub
    · exact Or.inl sub
    · exact Or.inr sub
  · have hm : FS (x i) k ∈ range f := by
      rw [← hf']
      exact Or.inr ⟨(i,k),rfl⟩
    obtain ⟨n,hn⟩ := hm
    exact ⟨n,(hs n).trans (inter_subset_right.trans hn.subset)⟩

variable {ι : Type} [LinearOrder ι]

theorem chain_directed {x : ι → ℕ → ℕ}
    (h : ∀ i j, i < j → Refines (x j) (x i)) (i j : ι) :
    ∃ k, Refines (x k) (x i) ∧ Refines (x k) (x j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ⟨j,h i j hlt,.refl _⟩
  · exact ⟨i,.refl _,.refl _⟩
  · exact ⟨i,.refl _,h j i hgt⟩

/-- A well-founded recursion with countably many constraints at each step. -/
theorem tower (hw : WellFounded ((· < ·) : ι → ι → Prop))
    (hc : ∀ i : ι, Countable (Iio i)) (A : ι → Set ℕ) :
    ∃ x : ι → ℕ → ℕ, (∀ i, Block (x i)) ∧
      (∀ i, FS (x i) 0 ⊆ A i ∨ FS (x i) 0 ⊆ (A i)ᶜ) ∧
      ∀ i j, i < j → Refines (x j) (x i) := by
  let P (i : ι) (g : ∀ j, j < i → ℕ → ℕ) (y : ℕ → ℕ) :=
    Block y ∧ (FS y 0 ⊆ A i ∨ FS y 0 ⊆ (A i)ᶜ) ∧ ∀ j (h : j < i), Refines y (g j h)
  let step (i : ι) (g : ∀ j, j < i → ℕ → ℕ) :=
    if h : ∃ y, P i g y then Classical.choose h else fun _ => 0
  let x := hw.fix (C := fun _ => ℕ → ℕ) step
  have spec (i : ι) : P i (fun j _ => x j) (x i) := by
    induction i using hw.induction with
    | h i ih =>
      let _ := hc i
      let f := fun j : Iio i => x j.val
      have hb (j : Iio i) : Block (f j) := (ih j.val j.property).1
      have hr : ∀ j k : Iio i, j < k → Refines (f k) (f j) :=
        fun j k hj => (ih k.val k.property).2.2 j.val hj
      obtain ⟨y,hy,hs,href⟩ := refine_family hb (chain_directed hr) (A i)
      have hex : ∃ y, P i (fun j _ => x j) y :=
        ⟨y,hy,hs,fun j hj => href ⟨j,hj⟩⟩
      have eq : x i = step i (fun j _ => x j) := hw.fix_eq step i
      rw [eq]
      unfold step
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
  exact ⟨x,fun i => (spec i).1, fun i => (spec i).2.1, fun i j => (spec j).2.2 i⟩

/-- Every member contains a finite-sums set which is itself a member. -/
def HasBasis (U : Ultrafilter ℕ) : Prop :=
  ∀ A ∈ U, ∃ x, Block x ∧ FS x 0 ∈ U ∧ FS x 0 ⊆ A

/-- Each deciding chain, independently of how it was constructed, determines
a free idempotent. At each index its decision agrees with that of the chain. -/
theorem of_deciding_family (A : ι → Set ℕ) (he : Function.Surjective A)
    {x : ι → ℕ → ℕ} (hb : ∀ i, Block (x i))
    (hs : ∀ i, FS (x i) 0 ⊆ A i ∨ FS (x i) 0 ⊆ (A i)ᶜ)
    (hr : ∀ i j, i < j → Refines (x j) (x i)) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ HasBasis U ∧
      (∀ B : Set ℕ, B ∈ U ↔ ∃ i k, FS (x i) k ⊆ B) ∧
      ∀ i, A i ∈ U ↔ FS (x i) 0 ⊆ A i := by
  obtain ⟨U,hf,hi,hu⟩ := common hb (chain_directed hr)
  have dec (i : ι) : A i ∈ U ↔ FS (x i) 0 ⊆ A i :=
    ⟨fun hm => (hs i).resolve_right fun hc' =>
      (Ultrafilter.compl_mem_iff_notMem.mp (mem_of_superset (hu i 0) hc')) hm,
      mem_of_superset (hu i 0)⟩
  have incl (B : Set ℕ) (hm : B ∈ U) : ∃ i, FS (x i) 0 ⊆ B := by
    obtain ⟨i,rfl⟩ := he B
    exact ⟨i,(dec i).mp hm⟩
  refine ⟨U,hf,hi,?_,fun B => ⟨?_,?_⟩,dec⟩
  · intro B hm
    obtain ⟨i,hi'⟩ := incl B hm
    exact ⟨x i,hb i,hu i 0,hi'⟩
  · intro hm
    obtain ⟨i,hi'⟩ := incl B hm
    exact ⟨i,0,hi'⟩
  · rintro ⟨i,k,hk⟩
    exact mem_of_superset (hu i k) hk

theorem of_enumeration (hw : WellFounded ((· < ·) : ι → ι → Prop))
    (hc : ∀ i : ι, Countable (Iio i)) (A : ι → Set ℕ) (he : Function.Surjective A) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ HasBasis U ∧
      ∃ x : ι → ℕ → ℕ, (∀ i, Block (x i)) ∧
        (∀ i j, i < j → Refines (x j) (x i)) ∧
        ∀ B : Set ℕ, B ∈ U ↔ ∃ i k, FS (x i) k ⊆ B := by
  obtain ⟨x,hb,hs,hr⟩ := tower hw hc A
  obtain ⟨U,hf,hi,b,eq,_⟩ := of_deciding_family A he hb hs hr
  exact ⟨U,hf,hi,b,x,hb,hr,eq⟩

theorem exists_free_idempotent : ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U := by
  obtain ⟨U,hf,hi,_⟩ := common (x := fun _ : Empty => fun _ => 0)
    (fun i => i.elim) (fun i => i.elim)
  exact ⟨U,hf,hi⟩

end Idempotent_Ultrafilters.Blocks
