module

public import Idempotent_Ultrafilters.Generated
public import Mathlib.Data.Set.SymmDiff

/-!
# Monotone characters and disjoint supports

Ultrafilter membership is a normalized monotone character of symmetric
difference. Selectivity separates the terms of any nonconstant presentation
of a limit on a large set of indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped symmDiff

theorem mem_xor (u : UF) (A B : Set ℕ) : A ∆ B ∈ u ↔ ¬ (A ∈ u ↔ B ∈ u) := by
  rw [Set.symmDiff_def, Ultrafilter.union_mem_iff, u.sdiff_mem_iff, u.sdiff_mem_iff]
  tauto

theorem ultrafilter_of_character (A : Set ℕ → Prop)
    (ha : ∀ x y, A (x ∆ y) ↔ ¬ (A x ↔ A y)) (hm : Monotone A) (ht : A Set.univ) :
    ∃ u : UF, ∀ x, x ∈ u ↔ A x := by
  have hc (x : Set ℕ) : A xᶜ ↔ ¬ A x := by
    have h := (ha x xᶜ).mp (by rw [symmDiff_compl_self]; exact ht)
    tauto
  have hi (x y : Set ℕ) (hx : A x) (hy : A y) : A (x ∩ y) := by
    by_contra h
    have hd := (ha x (x ∩ y)).mpr fun e => h (e.mp hx)
    apply (hc y).mp _ hy
    refine hm ?_ hd
    intro i he
    rcases he with ⟨hix, hn⟩ | ⟨hi, hn⟩
    · exact fun hiy => hn ⟨hix, hiy⟩
    · exact (hn hi.1).elim
  let F : Filter ℕ :=
    { sets := {x | A x}
      univ_sets := ht
      sets_of_superset := fun hx h => hm h hx
      inter_sets := fun hx hy => hi _ _ hx hy }
  have hf (s : Set ℕ) : sᶜ ∉ F ↔ s ∈ F := (not_congr (hc s)).trans not_not
  exact ⟨Ultrafilter.ofComplNotMemIff F hf, fun _ => Iff.rfl⟩

theorem Limits.disjoint {p r : UF} {f : ℕ → UF} (h : Limits p r f)
    (hp : IsSelective p) (hne : {n | f n ≠ r} ∈ p) :
    ∃ (D : ℕ → Set ℕ) (H : Set ℕ), H ∈ p ∧ (∀ i ∈ H, D i ∈ f i) ∧
      H.Pairwise (fun i j => Disjoint (D i) (D j)) := by
  have aux (i : ℕ) : ∃ C : Set ℕ, C ∈ r ∧ (f i ≠ r → Cᶜ ∈ f i) := by
    by_cases e : f i ≠ r
    · obtain ⟨C, hc, hf⟩ := separate e.symm
      exact ⟨C, hc, fun _ => hf⟩
    · exact ⟨univ, univ_mem, fun he => (e he).elim⟩
  choose C hc hf using aux
  obtain ⟨S, hs, hd⟩ := hp.diagonal (fun i => {j | C i ∈ f j})
    (fun i => (h _).mp (hc i))
  let H := S ∩ {n | f n ≠ r}
  let D (i : ℕ) := (C i)ᶜ ∩ ⋂ j ∈ H ∩ Iio i, C j
  have sep {i j : ℕ} (hi : i ∈ H) (hij : i < j) : Disjoint (D i) (D j) :=
    disjoint_left.mpr fun _ ha hb => ha.1 (mem_iInter₂.mp hb.2 i ⟨hi, hij⟩)
  refine ⟨D, H, inter_mem hs hne, ?_, ?_⟩
  · intro i hi
    have fin : (H ∩ Iio i).Finite := (finite_Iio i).subset inter_subset_right
    exact inter_mem (hf i hi.2) ((biInter_mem fin).mpr
      fun j hj => hd j hj.1.1 i hi.1 hj.2)
  · intro i hi j hj hij
    exact (lt_or_gt_of_ne hij).elim (sep hi) fun hji => (sep hj hji).symm

end Idempotent_Ultrafilters.Selective
