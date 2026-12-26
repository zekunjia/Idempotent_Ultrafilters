module

public import Idempotent_Ultrafilters.SecondProgramTests

/-! # A finite, transitively closed program presentation for the two-sorted theorem

Only the symbols in the numerical tests, the target, and the tuple encoding
receive names. Auxiliary functions are kept disjoint from those symbols.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Programs

open PRCode (Vocabulary)
open Fc.Programs (Head Root Line Allowed Checked Valid alphabet stock enlarge)

def termHeads : Term → List Head
  | .zero | .var _ => []
  | .succ p => termHeads p
  | .un h p => .unary h :: termHeads p
  | .bin h p q => .binary h :: (termHeads p ++ termHeads q)

def formHeads : Form → List Head
  | .eq a b => termHeads a ++ termHeads b
  | .mem a _ => termHeads a
  | .neg p | .ex p | .setEx p => formHeads p
  | .both p q => formHeads p ++ formHeads q

noncomputable def heads : List Head :=
  alphabet System.tests ++ .binary Primrec₂.natPair :: formHeads (truth.iff omega)

def value : Head → ℕ
  | .unary _ => 0
  | @Head.binary f _ => f 1 0

private theorem value_le (L : List Head) (b : Head) (m : b ∈ L) :
    value b ≤ (L.map value).sum := by
  induction L with
  | nil => exact (List.not_mem_nil m).elim
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|d
    · exact Nat.le_add_right _ _
    exact (ih d).trans (Nat.le_add_left ..)

noncomputable section

theorem filler (L : List Head) : ∃ p, PRCode.standard.binary p =
    fun _ _ => (L.map value).sum := PRCode.two_symbol (Primrec.const _).to₂

def reserved (L : List Head) : Vocabulary where
  unary := []
  binary := [(filler L).choose]
  first := by simp
  second := by simp

theorem names_disjoint (L : List Head) {n} (p : PRCode n) {f} (h : Primrec₂ f)
    (m : Head.binary h ∈ L) : symbol (reserved L) p ≠ f := by
  intro e
  have b : reserve (reserved L).binary = (L.map value).sum := by
    simp only [reserved,reserve,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,(filler L).choose_spec]
  have le : f 1 0 ≤ (L.map value).sum := value_le L _ m
  have a := congrFun (congrFun e 1) 0
  simp only [symbol,Nat.one_ne_zero,ite_false,marker,b] at a
  omega

def lines (V : Vocabulary) (L : List Head) (extra : List Root) : List Form :=
  (stock V L extra).map fun r => equationWith (reserved L) V r.2

theorem lines_sound (V : Vocabulary) (L : List Head) (extra : List Root) (D : Set (Set ℕ))
    (q : Form) (e : q ∈ lines V L extra) : q.holds (System.onNaturals D) [] [] := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
  exact equationWith_sound _ _ _ _

private theorem finite {V : Vocabulary} {L : List Head} {p : Form}
    (h : ∀ S : System, S.Base → Checked V (ops (reserved L) S) L → p.holds S [] []) :
    ∃ extra, Ground.Proof (lines V L extra) p := by
  let eqn := fun r : Line => equationWith (reserved L) V r.2
  let T := fun q => ∃ r : Line, Allowed L r ∧ q = eqn r
  obtain ⟨H,sub,d⟩ := Ground.finite_inputs (T := T) (p := p) (by
    intro S s a
    exact h S s fun r m => (equationWith_iff _ _ _ _).mp (a _ ⟨r,m,rfl⟩))
  obtain ⟨extra,m⟩ := enlarge (heads := L) (equ := eqn) sub V
  exact ⟨extra,Ground.complete fun S s a => d.sound S s fun q hq => a q (m hq)⟩

theorem closed_truth_iff_omega {V : Vocabulary} (a : Adequate V) :
    ∃ extra, Ground.Proof (lines V heads extra) (truth.iff omega) := by
  apply finite
  intro S s d
  have e : Checked V (ops (reserved heads) S) (alphabet System.tests) := by
    intro r m
    apply d
    apply Or.imp_right _ m
    intro u
    exact List.mem_map.mpr (by
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp u
      exact ⟨t,List.mem_append.mpr (.inl mt),rfl⟩)
  have b : (Valid.model e.valid).Arithmetic :=
    arithmetic_rewire (R := reserved heads) (U := Fc.Programs.selected V (ops (reserved heads) S))
      e.valid s
  exact Ground.Proof.sound Second.truth_iff_omega S s
    ((tests_iff S).mpr (e.transfer S.carrier b a))

end
end Idempotent_Ultrafilters.Higher.Second.Programs
