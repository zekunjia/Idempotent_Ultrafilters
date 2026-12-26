module

public import Idempotent_Ultrafilters.SoundBits

/-! # Sound decisions and arbitrary finite Boolean operations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set
open scoped Classical

variable {R : Family} {A B C : Mask} {e b c : Bool} {S T : Set ℕ}

theorem Solution.agree {I : Instance} (u : Solution I) {i j : ℕ} (h : I.test i = I.test j) :
    u.bit i = u.bit j := by
  apply Bool.eq_iff_iff.mpr
  rw [← u.adjacent (le_max_left i j),← u.adjacent (le_max_right i j),h]

theorem Occurs.sound (a : Occurs R A e S) (coh : Coherent R) : SoundOn R A e S :=
  fun _ _ d i => coh.compatible a d i

theorem SoundOn.restrict (a : SoundOn R A e S) (sub : (T \ S).Finite) :
    SoundOn R A e T := by
  intro c Y occ hi
  apply a c Y occ
  apply (hi.sdiff sub).mono
  exact fun _ h => ⟨by_contra fun n => h.2 ⟨h.1.1,n⟩,h.1.2⟩

/-- Only instances whose test range is closed under intersections are
needed here. Complements and sections are already part of the instance. -/
def BooleanTotal (R : Family) :=
  ∀ I : Instance, (∀ i j, I.test i ∩ I.test j ∈ range I.test) → ∃ u, R I u

theorem Total.booleanTotal (t : Total R) : BooleanTotal R := fun I _ => t I

private theorem algebra {F : Set Mask} (h : F.Countable) :
    ∃ t : ℕ → Mask, F ⊆ range t ∧ (∀ i, (t i)ᶜ ∈ range t) ∧
      (∀ i s, sec (t i) s ∈ range t) ∧ ∀ i j, t i ∩ t j ∈ range t := by
  let step (X : Set Mask) := X ∪ (fun A => Aᶜ) '' X ∪
    (fun p : Mask × Word => sec p.1 p.2) '' (X ×ˢ univ) ∪
    (fun p : Mask × Mask => p.1 ∩ p.2) '' (X ×ˢ X)
  let H := Nat.rec (motive := fun _ => Set Mask) (insert ∅ F) fun _ X => step X
  have cnt (n : ℕ) : (H n).Countable := by
    induction n with
    | zero => exact h.insert _
    | succ n ih =>
      exact ((ih.union (ih.image _)).union
        ((ih.prod (countable_univ : (univ : Set Word).Countable)).image _)).union
        ((ih.prod ih).image _)
  have mono : Monotone H := monotone_nat_of_le_succ fun _ _ hx =>
    Or.inl (Or.inl (Or.inl hx))
  have ne : (⋃ n, H n).Nonempty := ⟨∅,mem_iUnion.mpr ⟨0,Or.inl rfl⟩⟩
  obtain ⟨t,et⟩ := (countable_iUnion cnt).exists_eq_range ne
  have row (i) : ∃ n, t i ∈ H n := mem_iUnion.mp (et.symm.subset (mem_range_self i))
  refine ⟨t,fun _ hx => et.subset (mem_iUnion.mpr ⟨0,Or.inr hx⟩),?_,?_,?_⟩
  · intro i
    obtain ⟨n,hn⟩ := row i
    exact et.subset (mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inr ⟨_,hn,rfl⟩))⟩)
  · intro i s
    obtain ⟨n,hn⟩ := row i
    exact et.subset (mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨(t i,s),⟨hn,mem_univ _⟩,rfl⟩)⟩)
  · intro i j
    obtain ⟨n,hn⟩ := row i
    obtain ⟨m,hm⟩ := row j
    exact et.subset (mem_iUnion.mpr ⟨max n m+1,Or.inr ⟨(t i,t j),
      ⟨mono (le_max_left _ _) hn,mono (le_max_right _ _) hm⟩,rfl⟩⟩)

/-- A single word realizes all the bits from finitely many specified tests. -/
theorem BooleanTotal.sample {ι : Type*} [Finite ι] (t : BooleanTotal R)
    (hi : S.Infinite) (A : ι → Mask) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ x : Word, ∀ i, Occurs R (A i) (decide (x ∈ A i)) T := by
  obtain ⟨f,sub,com,sect,inter⟩ := algebra (countable_range A)
  let I : Instance := ⟨S,hi,f,com,sect⟩
  obtain ⟨u,hu⟩ := t I inter
  choose k e using fun i => show ∃ j, I.test j = A i from sub (mem_range_self i)
  obtain ⟨m,hm⟩ := (finite_range k).bddAbove
  refine ⟨range u.y,range_subset_iff.mpr u.inside,infinite_range_of_injective u.inc.injective,
    u.w m (m+1),fun i => ⟨I,u,hu,rfl,k i,?_,.inl (e i).symm⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← e i,u.adjacent (hm (mem_range_self i))]

theorem SoundOn.unique (a : SoundOn R A e S) (d : SoundOn R A b S)
    (t : BooleanTotal R) (hi : S.Infinite) : e = b := by
  obtain ⟨T,ts,ht,_,occ⟩ := t.sample hi (fun _ : Unit => A)
  have it : (S ∩ T).Infinite := ht.mono (subset_inter ts Subset.rfl)
  exact (a _ _ (occ ()) it).trans (d _ _ (occ ()) it).symm

/-- Any finite collection of sound premises transfers its pointwise
consequences to the same reservoir. -/
theorem SoundOn.infer {ι : Type*} [Finite ι] {A : ι → Mask} {b : ι → Bool}
    (sound : ∀ i, SoundOn R (A i) (b i) S) (t : BooleanTotal R) (coh : Coherent R)
    (step : ∀ x, (∀ i, x ∈ A i ↔ b i = true) → (x ∈ C ↔ c = true)) : SoundOn R C c S := by
  intro d Y occ hi
  let tests : Option ι → Mask := fun i => i.elim C A
  obtain ⟨T,ts,ht,x,p⟩ := t.sample hi tests
  have it : (S ∩ T).Infinite := ht.mono (subset_inter (ts.trans inter_subset_left) Subset.rfl)
  have iy : (Y ∩ T).Infinite := ht.mono (subset_inter (ts.trans inter_subset_right) Subset.rfl)
  have eq : d = decide (x ∈ C) := coh.compatible occ (p none) iy
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply Iff.symm
  apply step
  intro i
  have val : b i = decide (x ∈ A i) := sound i _ _ (p (some i)) it
  rw [val,decide_eq_true_eq]

/-- Every truth function of finitely many bits respects soundness. -/
theorem SoundOn.boolean {ι : Type*} [Finite ι] {A : ι → Mask} {b : ι → Bool}
    (sound : ∀ i, SoundOn R (A i) (b i) S) (t : BooleanTotal R) (coh : Coherent R)
    (op : (ι → Bool) → Bool) :
    SoundOn R {x | op (fun i => decide (x ∈ A i)) = true} (op b) S := by
  apply infer sound t coh
  intro x hx
  have eq : (fun i => decide (x ∈ A i)) = b := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hx i
  rw [mem_ofPred_eq,eq]

end Idempotent_Ultrafilters.Words
