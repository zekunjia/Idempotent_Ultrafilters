module

public import Idempotent_Ultrafilters.LawSingleBranch
public import Idempotent_Ultrafilters.SampleBoardRealize

/-! # The ultrafilter and simultaneous returns of a reflected generic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  (D : Board N) {X : Set ℕ} {G : Set I}

/-- Infinite simultaneous agreement over an arbitrary finite set of labels. -/
theorem infinite_hits (ret : ∀ n, D.ReturnAt X G n)
    (F : Finset V) (sub : ∀ a ∈ F, a ∈ N.labels) :
    {m ∈ X | ∀ a ∈ F, SampleNames.Hit S G N.yes a ↔ m ∈ N.row G a}.Infinite := by
  choose index select using D.full
  have bound : ∃ k, ∀ a ∈ F, ∃ i < k, D.label i = a := by
    let f := fun a : F => index a.val (sub _ a.property)
    have fin := finite_range f
    obtain ⟨b,hb⟩ := fin.bddAbove
    exact ⟨b+1,fun a ha => ⟨f ⟨a,ha⟩,Nat.lt_succ_of_le (hb ⟨⟨a,ha⟩,rfl⟩),
      select a (sub _ ha)⟩⟩
  intro fin
  obtain ⟨k,hk⟩ := bound
  obtain ⟨u,hu⟩ := fin.bddAbove
  obtain ⟨m,mx,le,e⟩ := ret (max k (u+1))
  apply (Nat.lt_of_succ_le ((le_max_right _ _).trans le)).not_ge
  apply hu
  refine ⟨mx,fun a ha => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hk a ha
  exact e i (hi.trans_le (le_max_left _ _))

theorem ultrafilter (h : TransitiveZF B) (g : S.GroundGeneric G)
    (full : N.Complete) (ret : ∀ n, D.ReturnAt X G n) :
    (∀ A, A ∈ reals (S.ext G) ↔ ∃ a ∈ N.labels, N.row G a = A) ∧
    ∃ w, family w ∈ S.ext G ∧ Mixed.FreeOn (reals (S.ext G)) w ∧
      ∀ a ∈ N.labels, N.row G a ∈ w ↔ SampleNames.Hit S G N.yes a := by
  classical
  obtain ⟨F,z,read,eq⟩ := N.reading G D.label D.entry D.full
  have ry : ∃ Y ⊆ X, Law.Realizes F z Y := by
    apply Law.realizer_iff.mpr
    intro L
    have sub : ∀ a ∈ L.image D.label, a ∈ N.labels := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact D.entry i
    apply (D.infinite_hits ret _ sub).mono
    exact fun m e => ⟨e.1,fun i hi => (eq i m).mp (e.2 _ (Finset.mem_image_of_mem _ hi))⟩
  obtain ⟨Y,_,hy⟩ := ry
  have cov := N.coverage h g read full
  obtain ⟨mw,free,_⟩ := N.realized h g read full hy
  obtain ⟨l,ml,onto,yes,row⟩ := read
  have test (i) : Law.testSet F z i = N.row G (l i) := Set.ext (row i)
  refine ⟨fun A => ?_,_,mw,free,?_⟩
  · rw [← cov]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,ml i,(test i).symm⟩
    rintro ⟨a,ha,rfl⟩
    obtain ⟨i,rfl⟩ := onto a ha
    exact ⟨i,test i⟩
  intro a ha
  obtain ⟨i,rfl⟩ := onto a ha
  rw [← test,answerFamily.answer hy]
  exact yes i

end Idempotent_Ultrafilters.Universe.Sample.Board
