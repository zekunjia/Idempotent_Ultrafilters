module

public import Idempotent_Ultrafilters.PinnedProfile

/-!
# Reading a relative free ultrafilter from a single realized sample

An enumeration of all test rows may belong only to the ambient universe.
Only the family of affirmative rows is needed in the earlier domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set
open Law (Tests Sample Realizes testSet)

def answerFamily (F : Tests) (s : Sample) : Mixed.Family :=
  {X | ∃ i, testSet F s i = X ∧ s.2 i = true}

namespace answerFamily

variable {B : Set V} {F : Tests} {s : Sample} {X Y : Set ℕ}

theorem lists (F : Tests) (s : Sample) : ListsFilter F s (answerFamily F s) :=
  fun _ hx => hx

theorem pseudo (hy : Realizes F s Y) : Pseudo (answerFamily F s) Y :=
  (lists F s).pseudo hy

theorem answer (hy : Realizes F s Y) (i : ℕ) :
    testSet F s i ∈ answerFamily F s ↔ s.2 i = true :=
  (hy.read _ (mem_range_self i)).trans (hy.answer i).symm

theorem subset (hr : range (testSet F s) = reals B) : answerFamily F s ⊆ reals B :=
  fun _ ⟨i,e,_⟩ => hr.subset ⟨i,e⟩

theorem mem_iff (hr : range (testSet F s) = reals B) (hy : Realizes F s Y)
    (hx : X ∈ reals B) : X ∈ answerFamily F s ↔ (Y \ X).Finite :=
  hy.read X (hr.symm.subset hx)

theorem free (h : TransitiveZF B) (hr : range (testSet F s) = reals B)
    (hy : Realizes F s Y) : Mixed.FreeOn (reals B) (answerFamily F s) := by
  have hsub := subset hr
  have p := pseudo hy
  refine ⟨hsub,(mem_iff hr hy (univ_real h)).mpr (by simp),?_,?_,?_,?_,?_⟩
  · intro e
    exact p.1 (by simpa using p.2 ∅ e)
  · intro A C a c ac
    exact (mem_iff hr hy c).mpr ((p.2 A a).subset (sdiff_subset_sdiff Subset.rfl ac))
  · intro A C a c
    apply (mem_iff hr hy (inter_mem_reals h (hsub a) (hsub c))).mpr
    apply ((p.2 A a).union (p.2 C c)).subset
    intro m e
    by_cases am : m ∈ A
    · exact .inr ⟨e.1,fun cm => e.2 ⟨am,cm⟩⟩
    · exact .inl ⟨e.1,am⟩
  · intro A a
    obtain ⟨i,rfl⟩ := hr.symm.subset a
    by_cases e : s.2 i = true
    · exact .inl ((answer hy i).mpr e)
    right
    apply (mem_iff hr hy (compl_mem_reals h a)).mpr
    obtain ⟨n,hn⟩ := hy.2 i
    apply (finite_Iio n).subset
    intro m hm
    have yes : F i s m = true := not_not.mp hm.2
    exact lt_of_not_ge fun le => e ((hn m hm.1 le).symm.trans yes)
  · intro n hn
    exact (p.inter hn hn) ((finite_singleton n).subset inter_subset_left)

end answerFamily

end Idempotent_Ultrafilters.Universe
