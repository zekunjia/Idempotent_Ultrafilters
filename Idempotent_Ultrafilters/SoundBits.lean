module

public import Idempotent_Ultrafilters.ArrayRequirements

/-! # Sound bits respect symmetric difference -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set
open scoped symmDiff Classical

variable {R : Family} {A B : Mask} {S Y : Set ℕ} {e b : Bool}

theorem Coherent.compatible (h : Coherent R) (ha : Occurs R A e S) (hb : Occurs R A b Y)
    (hi : (S ∩ Y).Infinite) : e = b := by
  cases e <;> cases b
  · rfl
  · exact (hi (h _ _ _ ha hb)).elim
  · exact (hi (by rw [inter_comm]; exact h _ _ _ hb ha)).elim
  · rfl

theorem Total.sample (ht : Total R) (hi : S.Infinite) (A B C : Mask) :
    ∃ T : Set ℕ, T.Infinite ∧ T ⊆ S ∧ ∃ t : Word,
      Occurs R A (decide (t ∈ A)) T ∧ Occurs R B (decide (t ∈ B)) T ∧
      Occurs R C (decide (t ∈ C)) T := by
  obtain ⟨_,⟨_,I,L,hL,rfl,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩,hT,hsub⟩ :=
    ht.dense A B C hi (Subset.rfl : S ⊆ S)
  let m := a+b+c
  let t := L.w m (m+1)
  have bits (i) (h : i ≤ m) : L.bit i = decide (t ∈ I.test i) := by
    have he := L.tests m (m+1) [] (by simp [indices]) i h
    change t ∈ signed _ _ at he
    cases e : L.bit i <;> simp [e,signed] at he <;> simp [he]
  have ho (i) (h : i ≤ m) :
      Occurs R (I.test i) (decide (t ∈ I.test i)) (range L.y) :=
    ⟨I,L,hL,rfl,i,bits i h,Or.inl rfl⟩
  exact ⟨_,hT,hsub,t,ho a (by unfold m; omega),ho b (by unfold m; omega),
    ho c (by unfold m; omega)⟩

theorem SoundOn.xor (ha : SoundOn R A e S) (hb : SoundOn R B b S)
    (ht : Total R) (hc : Coherent R) : SoundOn R (A ∆ B) (e ^^ b) S := by
  intro d Y hy hi
  obtain ⟨T,hT,hs,t,h1,h2,h3⟩ := ht.sample hi A B (A ∆ B)
  have hi' : (S ∩ T).Infinite := hT.mono (fun _ h => ⟨(hs h).1,h⟩)
  have hy' : (T ∩ Y).Infinite := hT.mono (fun _ h => ⟨h,(hs h).2⟩)
  rw [ha _ T h1 hi',hb _ T h2 hi',← hc.compatible h3 hy hy']
  by_cases hx : t ∈ A <;> by_cases hz : t ∈ B <;> simp [mem_symmDiff,hx,hz]

end Idempotent_Ultrafilters.Words
