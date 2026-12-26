module

public import Idempotent_Ultrafilters.SampleBoardTruth

/-! # Equivalence of the finite tests and actual generic readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {D : Board N} {H : Set I} {b : Bool} {A R U : Set ℕ}

open Bases (cell)

theorem sign_iff (h : TransitiveZF B) (hg : S.GroundGeneric H) (D : Board N)
    (b : Bool) :
    (∃ i, D.p i ∈ H ∧ D.diagram.sign b i) ↔
      ((∃ q ∈ H, S.code q ∈ D.positive) ↔ b = true) := by
  rw [← hg.says_iff h D.pos_mem b]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨_,m,e⟩
  · rintro ⟨p,m,e⟩
    obtain ⟨i,rfl⟩ := D.onto p
    exact ⟨i,m,e⟩

theorem pass_iff (h : TransitiveZF B) (hg : S.GroundGeneric H) :
    D.diagram.Pass b A R (D.p ⁻¹' H) ↔
      ((∃ q ∈ H, S.code q ∈ D.positive) ↔ b = true) ∧ A = N.row H D.maskLabel ∧
      ∀ j m, cell j m ∈ R ↔ D.agrees H j m := by
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · have hn : ¬ ((∃ q ∈ H, S.code q ∈ D.positive) ↔ (!b) = true) := by
        intro eq
        obtain ⟨i,hi,si⟩ := (sign_iff h hg D (!b)).mpr eq
        exact (e.2.2 i 0 0 hi).1 si
      cases b <;> simpa using hn
    · ext j
      by_cases m : j ∈ N.row H D.maskLabel
      · obtain ⟨i,hi,a⟩ := (mask_iff h hg D true j).mpr (by simp [m])
        exact iff_of_true ((e.2.2 i j 0 hi).2.1 a) m
      · obtain ⟨i,hi,a⟩ := (mask_iff h hg D false j).mpr (by simp [m])
        exact iff_of_false ((e.2.2 i j 0 hi).2.2.1 a) m
    · intro j m
      by_cases a : D.agrees H j m
      · obtain ⟨i,hi,v⟩ := (row_iff h hg D true j m).mpr (by simp [a])
        exact iff_of_true ((e.2.2 i j m hi).2.2.2.1 v) a
      · obtain ⟨i,hi,v⟩ := (row_iff h hg D false j m).mpr (by simp [a])
        exact iff_of_false ((e.2.2 i j m hi).2.2.2.2 v) a
  · rintro ⟨eq,rfl,rows⟩
    refine ⟨?_,?_,?_⟩
    · intro n
      obtain ⟨p,hp,ep⟩ := hg.2 _ (D.ground n) (D.dense n)
      obtain ⟨i,rfl⟩ := D.onto p
      exact ⟨i,hp,ep⟩
    · intro i j hi
      refine ⟨hg.1.upward hi,fun hj => ?_⟩
      obtain ⟨r,_,x,y⟩ := hg.1.common hi hj
      exact ⟨r,x,y⟩
    · intro i j m hi
      refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
      · have d := eq.symm.trans ((sign_iff h hg D (!b)).mp ⟨i,hi,e⟩)
        cases b <;> simp at d
      · exact ((mask_iff h hg D true j).mp ⟨i,hi,e⟩).mpr rfl
      · exact fun t => Bool.false_ne_true (((mask_iff h hg D false j).mp ⟨i,hi,e⟩).mp t)
      · exact (rows j m).mpr (((row_iff h hg D true j m).mp ⟨i,hi,e⟩).mpr rfl)
      · exact fun t => Bool.false_ne_true
          (((row_iff h hg D false j m).mp ⟨i,hi,e⟩).mp ((rows j m).mp t))

end Idempotent_Ultrafilters.Universe.Sample.Board
