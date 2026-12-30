module

public import Idempotent_Ultrafilters.SecondBridgeTowers
import all Idempotent_Ultrafilters.SecondProgramLibrary

/-! # A closed finite derivation, including both index translations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Programs
open Fc.Programs (Checked Root)

noncomputable def comparison : Form :=
  Oracle.comparison.both <| translations.both <|
    (omega.iff atZeroOmega).both (omega.iff atPairOmega)

theorem prove (S : System) (s : S.Base) (d : Checked vocabulary (ops names S) heads) :
    comparison.holds S [] [] := by
  have h := formally_sound s d
  have e := valid_checks s d
  rw [checks,List.forall_mem_append] at e
  obtain ⟨v,a⟩ := e
  have old := Oracle.compare_towers.sound S s ((tests_iff S).mpr v)
  have w := System.truth_iff_oj s v
  simp only [System.tests,List.forall_mem_append] at v
  obtain ⟨⟨⟨⟨m,b⟩,c⟩,t⟩,j⟩ := v
  let l := (Tables.valid_tests S.carrier).mp m
  let C := s.model l
  have : C.SyntaxLaws := ⟨fun _ => (Tables.valid_syntaxTests S.carrier).mp b⟩
  have : C.DomainLaws := ⟨fun _ => (Tables.valid_domainTests S.carrier).mp c⟩
  have : C.ShortTraces := C.shortTraces_of_tests t
  have : C.JumpLaws := C.jumpLaws_of_tests j
  rw [comparison,Form.holds,Form.holds,Form.holds,Form.holds_iff,Form.holds_iff,holds_omega]
  exact ⟨old,h.translations_hold,w.symm.trans (zero_equivalence h s l),
    w.symm.trans (pair_equivalence h s l a)⟩

/-- Include the definitions of every explicitly called program, whether
or not compactness used all their equations. -/
noncomputable def routines : List Root := [
    ⟨_,fromDiag⟩,⟨_,toDiag⟩,⟨_,part true⟩,⟨_,part false⟩,
    ⟨_,PRCode.history.length⟩,⟨_,PRCode.entry⟩,⟨_,PRCode.sub⟩]

theorem closed :
    ∃ extra, let H := lines vocabulary heads (routines ++ extra)
             (∀ q ∈ H, ∀ D : Set (Set ℕ), q.holds (System.onNaturals D) [] []) ∧
             Ground.Proof H comparison := by
  obtain ⟨extra,d⟩ := Programs.finite (V := vocabulary) (L := heads) (p := comparison) prove
  refine ⟨extra,fun q m D => lines_sound _ _ _ D q m,?_⟩
  apply Ground.complete
  intro S s a
  apply d.sound S s
  intro q m
  apply a
  unfold lines Fc.Programs.stock Fc.Programs.library at m ⊢
  simp only [List.append_assoc,List.flatMap_append,List.map_append,List.mem_append] at m ⊢
  exact m.imp_right Or.inr

end Idempotent_Ultrafilters.Higher.Second.Bridge
