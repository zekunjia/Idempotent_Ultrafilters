module

public import Idempotent_Ultrafilters.PureMeet

/-! # Preserving specified initial digits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

theorem adjust {X : Set ℕ} (hx : Pseudo w X) (q : Cond M w) :
    ∃ Y : Set ℕ, Pseudo w Y ∧ q ∈ through M w Y := by
  refine ⟨q.val.s ∪ X ∩ q.val.A, ⟨?_,?_⟩, subset_union_left,
    union_subset_union_right _ inter_subset_right⟩
  · apply (hx.1.sdiff (hx.2 _ q.property)).mono
    exact fun _ hj => Or.inr ⟨hj.1,of_not_not fun e => hj.2 ⟨hj.1,e⟩⟩
  · intro B hb
    apply (q.val.fin.union (hx.2 B hb)).subset
    rintro j ⟨hj,hj'⟩
    exact hj.imp id (fun e => ⟨e.1,hj'⟩)

theorem realize_digits (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) w)
    {X : Set ℕ} (hx : Pseudo w X) (ha : A.Infinite)
    {p q : Cond M w} (hp : p ∈ through M w A) (hq : q ∈ through M w A) (i : ℕ) :
    ∃ Y : Set ℕ, Pseudo w Y ∧ p ∈ through M w Y ∧ q ∈ through M w Y ∧ (i ∈ A ↔ i ∈ Y) := by
  obtain ⟨n,hn,lt⟩ := ha.exists_gt i
  obtain ⟨s,hs,eq⟩ := through_stem h hf A n
  have f := through_filter h hf ha
  obtain ⟨r,hr,rp,rq⟩ := f.common hp hq
  obtain ⟨t,_,tr,ts⟩ := f.common hr hs
  obtain ⟨Y,hy,yt⟩ := adjust hx t
  have g := through_filter h hf hy.1
  have ys := g.upward yt ts
  refine ⟨Y,hy,g.upward yt (tr.trans rp),g.upward yt (tr.trans rq),?_⟩
  have ns : n ∈ s.val.s := by rw [eq]; exact ⟨hn,mem_Iic.mpr le_rfl⟩
  constructor
  · intro hi
    apply ys.1
    rw [eq]; exact ⟨hi,mem_Iic.mpr lt.le⟩
  · intro hi
    exact hs.1 ((ys.2 hi).resolve_right fun e => lt.not_ge (s.val.lt n ns i e).le)

end Pure

end Idempotent_Ultrafilters.Universe
