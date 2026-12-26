module

public import Idempotent_Ultrafilters.Rectangles
public import Idempotent_Ultrafilters.RowCharacter

/-! # Extracting a regular family of monotone rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical symmDiff

variable {p v : UF} {D E x y a b : Mask} {f : Test}

theorem fill_nested (D E a b x : Mask) :
    fill D a (fill E b x) = fill (E ∩ D) (fill D a b) x := by
  ext i
  simp only [fill,mem_union,Set.mem_sdiff,mem_inter_iff]
  tauto

theorem fill_mono (D a : Mask) : Monotone (fill D a) :=
  fun _ _ h _ hi => hi.elim Or.inl fun e => Or.inr ⟨h e.1,e.2⟩

theorem fill_mem (h : D ∈ v) : fill D a x ∈ v ↔ x ∈ v := by
  constructor
  · intro hx
    exact mem_of_superset (inter_mem hx h) fun i hi =>
      hi.1.elim (fun e => (e.2 hi.2).elim) (fun e => e.1)
  · exact fun hx => mem_of_superset (inter_mem hx h) subset_union_right

theorem regular_of_no_patch (hm : Monotone f)
    (hn : ∀ D ∈ v, ∀ w, ¬ ∀ x, f (fill D w x) ↔ x ∈ v) : Regular v f := by
  intro D hd w
  by_contra h
  apply hn D hd w
  intro x
  have hl : ¬ Local v f (fill D w x) := fun hx => h ⟨_,near_fill D w x,hx⟩
  constructor
  · intro hx
    by_contra hs
    apply hl
    refine ⟨D ∩ xᶜ,inter_mem hd (Ultrafilter.compl_mem_iff_notMem.mpr hs),fun y hy =>
      iff_of_true hx (hm ?_ hx)⟩
    intro i hi
    exact (hy i (fun e => hi.elim (fun t => t.2 e.1) (fun t => e.2 t.1))).mp hi
  · intro hx
    by_contra hs
    apply hl
    refine ⟨D ∩ x,inter_mem hd hx,fun y hy => iff_of_false hs (fun hf => hs (hm ?_ hf))⟩
    intro i hi
    by_cases h' : i ∈ D ∩ x
    · exact Or.inr ⟨h'.2,h'.1⟩
    · exact (hy i h').mpr hi

theorem regular_fill (hm : Monotone f)
    (hn : ∀ D ∈ v, ∀ w, ¬ ∀ x, f (fill D w x) ↔ x ∈ v)
    (hd : D ∈ v) (a : Mask) : Regular v (fun x => f (fill D a x)) := by
  apply regular_of_no_patch (hm.comp (fill_mono D a))
  intro E he w h
  apply hn (E ∩ D) (inter_mem he hd) (fill D a w)
  intro x
  rw [← fill_nested]
  exact h x

theorem Local.lift (h : Local v (fun z => f (fill D a z)) x) (hd : D ∈ v) :
    Local v f (fill D a x) := by
  obtain ⟨E,he,h⟩ := h
  refine ⟨D ∩ E,inter_mem hd he,fun y hy => ?_⟩
  have h1 : Near E x (fill D x y) := by
    intro i hi
    by_cases hi' : i ∈ D
    · have h' := hy i (fun e => hi e.2)
      simpa [fill,hi'] using h'
    · exact near_fill _ _ _ _ hi'
  have h2 : fill D a (fill D x y) = y := by
    ext i
    by_cases hi : i ∈ D
    · simp [fill,hi]
    · simpa [fill,hi] using hy i (fun e => hi e.1)
  exact (h _ h1).trans (iff_of_eq (congrArg f h2))

theorem fill_xor (D a b x y : Mask) :
    fill D a x ∆ fill D b y = fill D (a ∆ b) (x ∆ y) := by
  ext i
  by_cases hi : i ∈ D <;> simp [fill,mem_symmDiff,hi]

theorem boxed_law (Q : Box v)
    (he : ∀ R : Box v, R.Inside Q →
      ∃ u w, R.Has u w ∧ (f (u ∆ w) ↔ ¬ (f u ↔ f w)))
    (x y : Mask) (hx : Local v (fun z => f (fill Q.D Q.x z)) x)
    (hy : Local v (fun z => f (fill Q.D Q.y z)) y)
    (hz : Local v (fun z => f (fill Q.D (Q.x ∆ Q.y) z)) (x ∆ y)) :
    f (fill Q.D (Q.x ∆ Q.y) (x ∆ y)) ↔ ¬(f (fill Q.D Q.x x) ↔ f (fill Q.D Q.y y)) := by
  obtain ⟨D,hd,hD⟩ := hx.lift Q.large
  obtain ⟨E,hE,he'⟩ := hy.lift Q.large
  obtain ⟨F,hF,hf⟩ := hz.lift Q.large
  let R : Box v := ⟨Q.D ∩ (D ∩ (E ∩ F)),inter_mem Q.large (inter_mem hd (inter_mem hE hF)),
    fill Q.D Q.x x,fill Q.D Q.y y⟩
  obtain ⟨u,w,⟨hu,hw⟩,eq⟩ := he R ⟨inter_subset_left,near_fill _ _ _,near_fill _ _ _⟩
  have hxy : Near F (fill Q.D (Q.x ∆ Q.y) (x ∆ y)) (u ∆ w) := by
    rw [← fill_xor]
    exact (hu.xor hw).mono (fun _ h => h.2.2.2)
  rw [hf _ hxy,hD _ (hu.mono (fun _ h => h.2.1)),he' _ (hw.mono (fun _ h => h.2.2.1))]
  exact eq

theorem both_local {g : ℕ → Test} (h : ∀ i, Regular v (g i)) (A : Mask) :
    ∃ z, ∀ i, Local v (g i) z ∧ Local v (g i) (z ∆ A) := by
  have aux (i : ℕ) (Q : Box v) : ∃ R : Box v, R.Inside Q ∧
      ∀ z, Near R.D R.x z → Local v (g i) z ∧ Local v (g i) (z ∆ A) := by
    obtain ⟨x,hx,hl⟩ := h i _ Q.large Q.x
    obtain ⟨E,he,hE⟩ := hl.transport
    obtain ⟨y,hy,hly⟩ := h i _ (inter_mem he Q.large) (x ∆ A)
    obtain ⟨F,hf,hF⟩ := hly.transport
    have hz := hy.xor (Near.refl _ A)
    rw [symmDiff_symmDiff_cancel_right] at hz
    let R : Box v := ⟨F ∩ (E ∩ Q.D),inter_mem hf (inter_mem he Q.large),y ∆ A,Q.y⟩
    refine ⟨R,⟨fun _ h' => h'.2.2,hx.trans (hz.mono inter_subset_right),Near.refl _ _⟩,?_⟩
    intro z he'
    have h' := he'.xor (Near.refl _ A)
    change Near R.D ((y ∆ A) ∆ A) (z ∆ A) at h'
    rw [symmDiff_symmDiff_cancel_right] at h'
    exact ⟨(hE z ((hz.mono inter_subset_left).trans (he'.mono (fun _ t => t.2.1)))).1,
      (hF _ (h'.mono inter_subset_left)).1⟩
  choose step hstep hloc using aux
  let F : ℕ → Box v := Nat.rec (.start v) step
  obtain ⟨x,_,hx⟩ := Box.fusion F (fun i => hstep i (F i))
  exact ⟨x,fun i => hloc i (F i) x (hx (i+1)).1⟩

end Idempotent_Ultrafilters.Selective
