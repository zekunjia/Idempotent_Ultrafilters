module

public import Idempotent_Ultrafilters.FcElementaryModel
public import Idempotent_Ultrafilters.FcPureLift

/-!
# Polynomial pairing and numerical projection in combinator chains

The constructor and both decoders are represented by terms regardless
of the arithmetic rules. The decoding equations are explicit hypotheses,
and are distinct from closure under existential projection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

open SmallSearch
open Lambda.Henkin (Frame)

variable {rules : ArithmeticRules} (C : Chain rules)

def polynomial (x y : C.Num) : C.Num :=
  let s := C.binary Primrec.nat_add x y
  C.binary Primrec.nat_add (C.binary Primrec.nat_mul s s) x

def firstIndex (z : C.Num) : C.Num :=
  C.unary ((Primrec.fst.comp Primrec.unpair).comp Frame.reindex_pr) z

def secondIndex (z : C.Num) : C.Num :=
  C.unary ((Primrec.snd.comp Primrec.unpair).comp Frame.reindex_pr) z

theorem realizes_polynomial (x y : Elem C R) :
    C.carrier.Realizes (fun i => C.polynomial (apply C 0 N x i) (apply C 0 N y i)) := by
  obtain ⟨s,hs⟩ := C.binaryReal Primrec.nat_add x y
  obtain ⟨t,ht⟩ := C.binaryReal Primrec.nat_mul s s
  obtain ⟨z,hz⟩ := C.binaryReal Primrec.nat_add t x
  refine ⟨z,fun i => (hz i).trans ?_⟩
  exact congrArg (fun v => C.binary Primrec.nat_add v (apply C 0 N x i))
    ((ht i).trans (congrArg₂ (C.binary Primrec.nat_mul) (hs i) (hs i)))

theorem realizes_firstIndex (x : Elem C R) :
    C.carrier.Realizes (fun i => C.firstIndex (apply C 0 N x i)) :=
  C.unaryReal ((Primrec.fst.comp Primrec.unpair).comp Frame.reindex_pr) x

theorem realizes_secondIndex (x : Elem C R) :
    C.carrier.Realizes (fun i => C.secondIndex (apply C 0 N x i)) :=
  C.unaryReal ((Primrec.snd.comp Primrec.unpair).comp Frame.reindex_pr) x

variable {C}

theorem holds_positions :
    C.Holds C.emptyAssignment positions ↔ ∀ i j, C.firstIndex (C.polynomial i j) = i ∧
      C.secondIndex (C.polynomial i j) = j := by
  rw [positions,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro j
  rw [holds_and,holds_eq,holds_eq]
  rfl

theorem polynomial_inj (h : C.Holds C.emptyAssignment positions) {i j x y : C.Num}
    (e : C.polynomial i j = C.polynomial x y) : i = x ∧ j = y := by
  have d := holds_positions.mp h
  exact ⟨(d i j).1.symm.trans ((congrArg _ e).trans (d x y).1),
    (d i j).2.symm.trans ((congrArg _ e).trans (d x y).2)⟩

def Projects (C : Chain rules) : Prop :=
  ∀ f : Elem C R, ∃ g : Elem C R, ∀ i, apply C 0 N g i = C.zero ↔
    ∃ j, apply C 0 N f (C.polynomial i j) = C.zero

theorem holds_projection : C.Holds C.emptyAssignment projection ↔ C.Projects := by
  rw [projection,holds_all,Projects,(embed_surjective C R).forall]
  apply forall_congr'
  intro f
  rw [represents,holds_ex,(embed_surjective C R).exists]
  apply exists_congr
  intro g
  rw [shows,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_iff,holds_next,project,holds_ex,(embed_surjective C N).exists]
  apply iff_congr
  · exact holds_eq
  apply exists_congr
  intro j
  exact holds_eq

theorem projects_of_tables {C : Chain .elementary} (c : C.Holds C.emptyAssignment coding)
    (t : C.Holds C.emptyAssignment truthSets) : C.Projects := by
  have d : BasicProof (Γ := []) [coding,tables] projection :=
    projection_of_tables (conversion_of_coding first) (Proof.add first)
  apply holds_projection.mp
  apply proof d
  intro q hq
  rcases List.mem_cons.mp hq with rfl | m
  · exact c
  obtain rfl := List.mem_singleton.mp m
  exact t

namespace ElementaryBase

variable {C : Chain .elementary} (h : C.ElementaryBase)

include h

theorem indices (i j : C.Num) : C.firstIndex (C.polynomial i j) = i ∧
    C.secondIndex (C.polynomial i j) = j :=
  holds_positions.mp (holds_and.mp h.laws).1 i j

theorem projects : C.Projects :=
  projects_of_tables (holds_and.mp h.laws).2 h.truth

end ElementaryBase

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
