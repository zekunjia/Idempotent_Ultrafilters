module

public import Idempotent_Ultrafilters.RegularRows

/-! # From monotone limit tests to actual ultrafilter rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped symmDiff Classical

variable {v p : UF} {g f : Test} {H : Mask}

structure Affine (v : UF) (f g : Test) : Prop where
  depends : ∃ D ∈ v, ∀ x y, Near D x y → (g x ↔ g y)
  agrees : ∀ x, Local v f x → (f x ↔ g x)
  mono : Monotone g
  linear : ∀ x y, (¬ (g (x ∆ y) ↔ g ∅)) ↔ ¬ (g x ↔ g y)

theorem Affine.toUF (h : Affine v f g) (ht : ¬ (g univ ↔ g ∅)) :
    ∃ u : UF, u ≠ v ∧ (∀ x, Local v f x → (f x ↔ x ∈ u)) ∧
      ∀ x, x ∈ u ↔ ¬ (g x ↔ g ∅) := by
  have hn : ¬ g ∅ := fun h' => ht (iff_of_true (h.mono (empty_subset _) h') h')
  have hi : g univ := by tauto
  have add (x y : Mask) : g (x ∆ y) ↔ ¬ (g x ↔ g y) := by simpa [hn] using h.linear x y
  obtain ⟨u,hu⟩ := ultrafilter_of_character g add h.mono hi
  refine ⟨u,?_,fun x hx => (h.agrees x hx).trans (hu x).symm,fun x => by simp [hu,hn]⟩
  rintro rfl
  obtain ⟨D,hd,he⟩ := h.depends
  exact hn ((he D ∅ (fun i hi => iff_of_false hi (notMem_empty i))).mp ((hu D).mp hd))

theorem on_large {A B : Mask} (hh : H ∈ p) (h : ∀ n ∈ H, n ∈ A ↔ n ∈ B) :
    A ∈ p ↔ B ∈ p :=
  ⟨fun ha => mem_of_superset (inter_mem hh ha) fun i hi => (h i hi.1).mp hi.2,
    fun hb => mem_of_superset (inter_mem hh hb) fun i hi => (h i hi.1).mpr hi.2⟩

theorem affine_limit {a g : ℕ → Test} (he : Converges p v a)
    (hr : ∀ i, Regular v (a i)) (hh : H ∈ p) (hg : ∀ i ∈ H, Affine v (a i) (g i)) :
    Converges p v (fun i x => ¬ (g i x ↔ g i ∅)) := by
  intro x
  obtain ⟨z,hz⟩ := both_local hr x
  have law : x ∈ v ↔ ¬ (z ∈ v ↔ z ∆ x ∈ v) := by rw [mem_xor]; tauto
  rw [law,he z,he (z ∆ x),← mem_xor]
  apply on_large hh
  intro i hi
  have h := hg i hi
  have e := h.linear z (z ∆ x)
  rw [symmDiff_symmDiff_cancel_left] at e
  simp only [mem_symmDiff,mem_ofPred_eq,h.agrees _ (hz i).1,h.agrees _ (hz i).2,e]
  tauto

theorem extract {f : ℕ → Test} (hp : IsSelective p) (he : Converges p v f)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i D, D ∈ v → ∀ w,
      ¬ ∀ x, f i (fill D w x) ↔ x ∈ v) :
    ∃ B ∈ v, ∃ (w : Mask) (u : ℕ → UF), Limits p v u ∧
      {i | u i ≠ v ∧ ∀ x, Local v (fun y => f i (fill B w y)) x →
        (f i (fill B w x) ↔ x ∈ u i)} ∈ p := by
  obtain ⟨Q,hQ⟩ := rectangle hp he
  let H := {i | ∀ R : Box v, R.Inside Q →
      ∃ x y, R.Has x y ∧ (f i (x ∆ y) ↔ ¬ (f i x ↔ f i y))}
  let a := fun i x => f i (fill Q.D Q.x x)
  have hr (i) : Regular v (a i) := regular_fill (hm i) (hn i) Q.large Q.x
  have ha : Converges p v a := fun x => fill_mem (a := Q.x) Q.large |>.symm.trans (he _)
  have aux (i : ℕ) : ∃ g, i ∈ H → Affine v (a i) g := by
    by_cases hi : i ∈ H
    · obtain ⟨g,D,hd,hg,h1,h2,h3⟩ := regular_character (hr i)
        (regular_fill (hm i) (hn i) Q.large Q.y)
        (regular_fill (hm i) (hn i) Q.large (Q.x ∆ Q.y))
        ((hm i).comp (fill_mono _ _)) (boxed_law Q hi)
      exact ⟨g,fun _ => ⟨⟨D,hd,hg⟩,h1,h2,h3⟩⟩
    · exact ⟨a i,fun h => (hi h).elim⟩
  choose g hg using aux
  have hl := affine_limit ha hr (show H ∈ p from hQ) hg
  let T := H ∩ {i | ¬ (g i univ ↔ g i ∅)}
  have ht : T ∈ p := inter_mem hQ ((hl _).mp univ_mem)
  have ex (i) : ∃ u : UF, i ∈ T → u ≠ v ∧
      (∀ x, Local v (a i) x → (a i x ↔ x ∈ u)) ∧ ∀ x, x ∈ u ↔ ¬ (g i x ↔ g i ∅) := by
    by_cases hi : i ∈ T
    · obtain ⟨u,hu⟩ := (hg i hi.1).toUF hi.2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨v,fun h => (hi h).elim⟩
  choose u hu using ex
  refine ⟨Q.D,Q.large,Q.x,u,fun A => (hl A).trans ?_,?_⟩
  · exact on_large ht (fun i hi => ((hu i hi).2.2 A).symm)
  · exact mem_of_superset ht (fun i hi => ⟨(hu i hi).1,(hu i hi).2.1⟩)

end Idempotent_Ultrafilters.Selective
