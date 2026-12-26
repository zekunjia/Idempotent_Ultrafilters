module

public import Idempotent_Ultrafilters.ProgramSplitVocabulary
public import Idempotent_Ultrafilters.LambdaTwins

/-! # Real operations obtained by running the selected programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open PRCode PRCode.Vocabulary

variable {C : Chain .recursion} {x y : Args C Γ → C.Num}

theorem Poly.runOne (u : Poly C Γ x) (p : PRCode 1) :
    Poly C Γ fun e => C.programs.unary p (x e) :=
  Poly.program p (x := fun e => v1 (x e)) fun i => by
    fin_cases i
    exact u

theorem Poly.runTwo (u : Poly C Γ x) (p : PRCode 2) (v : Poly C Γ y) :
    Poly C Γ fun e => C.programs.binary p (x e) (y e) :=
  Poly.program p (x := fun e => v2 (x e) (y e)) fun i => by
    fin_cases i
    · exact u
    · exact v

noncomputable abbrev Chain.labelsFrame (C : Chain .recursion) : Frame false where
  toCarrier := labels.carrier C
  localRules _ := (labels.implements C).base_tests labels_tree.toWordOps C.programs_arithmetic
  fullRules := by simp
  succ_ne_zero := C.succ_ne_zero
  positive x := ((labels.implements C).base_tests labels_tree.toWordOps
    C.programs_arithmetic).positive x C.zero C.zero C.zero
  identity := C.represent Poly.last
  constant x := C.represent (.const x)
  compose a b := C.represent ((Poly.const a).app ((Poly.const b).app Poly.last))
  pointwise h a := C.represent (((Poly.const a).app Poly.last).runOne (labels.oneCode h))
  zip h a b := C.represent (((Poly.const a).app Poly.last).runTwo (labels.twoCode h)
    ((Poly.const b).app Poly.last))
  real_induction := C.real_induction

namespace TreeCode

noncomputable abbrev language := labels.expansion

theorem le_program (C : Chain .recursion) (i j : C.Num) :
    C.labelsFrame.LE i j ↔ C.programs.Le i j := by
  change (labels.carrier C).binary Primrec.nat_sub i j = C.zero ↔ _
  rw [(labels.implements C).as_sub labels_tree.toCore]
  rfl

theorem lt_program (C : Chain .recursion) (i j : C.Num) :
    C.labelsFrame.LT i j ↔ C.programs.Lt i j := not_congr (le_program C j i)

theorem len_program (C : Chain .recursion) :
    C.labelsFrame.len = C.programs.len :=
  (labels.implements C).as_len labels_tree.toWordOps

theorem bit_program (C : Chain .recursion) :
    C.labelsFrame.bit = C.programs.bit :=
  (labels.implements C).as_bit labels_tree.toWordOps

end TreeCode

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
