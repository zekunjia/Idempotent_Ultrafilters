module

public import Idempotent_Ultrafilters.SecondOracleCriterion

/-! # Jump at pairs (input, program)

The evaluator inlines one compiled primitive recursive trace generator.
That program has a projection branch and a stage branch. Its recursive
queries use paired addresses, not diagonal jump addresses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open scoped Classical
open Internal.Jump.Verification

section

variable {indexed : Bool} (C : Frame indexed)

def queryAt (c r z : C.Num) :=
  C.pair (C.pair c (C.pair (C.succ C.zero) (C.pair r z))) c

noncomputable def pairedTrace (v : C.Num) :=
  let c := C.left (C.left v)
  let tag := C.left (C.right (C.left v))
  let a := C.right (C.right (C.left v))
  let r := C.left a
  let z := C.right a
  if tag = C.zero then C.traceOne (C.pair a (C.right v)) 1
  else if r = C.zero then C.traceOne (C.right z) 1
  else C.emit (C.queryAt c (C.unary Primrec.pred r)) z (C.right v)

theorem paired_uniform : Uniform fun D => D.pairedTrace := by
  have c := Uniform.input.left.left
  have tag := Uniform.input.left.right.left
  have a := Uniform.input.left.right.right
  have r := a.left
  have z := a.right
  exact tag.branch ((a.pair Uniform.input.right).one 1) <|
    r.branch (z.right.one 1) (Uniform.emit
      (loc := fun D v => D.queryAt (D.left (D.left v))
        (D.unary Primrec.pred (D.left (D.right (D.right (D.left v))))))
      (fun p => (c.pair ((Uniform.num 1).pair ((r.unary Primrec.pred).pair p))).pair c)
      z Uniform.input.right)

noncomputable def pairedTerm := Classical.choose paired_uniform
noncomputable def pairedMachine := compileTrace pairedTerm

theorem paired_value (x : C.Num) :
    C.calc (fun _ => x) pairedTerm = C.pairedTrace x :=
  Classical.choose_spec paired_uniform C x

theorem pure_poly {Γ : Ctx} {x : Args C Γ → C.Num} (p : Pure) (d : Poly C Γ x) :
    Poly C Γ fun e => C.calc (fun _ => x e) p := by
  induction p with
  | var => exact d
  | zero => exact .const _
  | succ _ ih => exact ih.succ
  | prim h _ ih => exact ih.unary h
  | bin h _ _ ih jh => exact ih.binary h jh

end

variable (C : Frame false)

noncomputable def pairCode := C.numeral pairedMachine.code

def inlineCall (Y : C.Num → Prop) (x : C.Num) :=
  ∃ w, C.jump Y traceTest (C.calc (fun _ => C.pair x w) pairedTerm)

def pairedTransition (Y : C.Num → Prop) (z : C.Num) :=
  (C.right z = C.pairCode → C.inlineCall Y (C.left z)) ∧
  (C.right z ≠ C.pairCode → C.jump Y step (C.binary indexNat_pr (C.right z) (C.left z)))

theorem paired_generate [C.SyntaxLaws] (h : C.SatAll) : C.Towers C.pairedTransition := by
  let inlineOp : Op C :=
    .ex (.pre (fun n => C.calc (fun _ => C.pair (C.left (C.left n)) (C.right n)) pairedTerm)
      (C.pure_poly _ (Poly.last.left.left.pair Poly.last.right)) (Op.ofJump C traceTest))
  let other : Op C := .pre (fun n => C.binary indexNat_pr (C.right n) (C.left n))
    (Poly.last.right.binary indexNat_pr Poly.last.left) (Op.ofJump C step)
  apply C.generates h _ (Op.branch (fun z => C.right z = C.pairCode)
    (Numeric.eq Poly.last.right (.const _)) inlineOp other)
  intro Y z
  rw [Op.eval_branch]
  by_cases d : C.right z = C.pairCode <;>
    simp [pairedTransition,inlineCall,inlineOp,other,Op.eval,Op.eval_ofJump,d]

theorem paired_compiled (Y : C.Num → Prop) (x : C.Num) :
    C.pairedTransition Y (C.pair x C.pairCode) ↔
      ∃ w, C.jump Y traceTest (C.pairedTrace (C.pair x w)) := by
  simp [pairedTransition,inlineCall,paired_value]

noncomputable def pairedAccess [C.ShortTraces] : C.Access C.pairedTransition where
  project i := C.pair (C.pair C.pairCode (C.pair C.zero i)) C.pairCode
  stage := C.queryAt C.pairCode
  first := ((Poly.const _).pair ((Poly.const _).pair Poly.last)).pair (Poly.const _)
  later := ((Poly.const _).pair ((Poly.const _).pair (Poly.last.wk.pair Poly.last))).pair
    (Poly.const _)
  projects Y i := by
    rw [C.paired_compiled]
    simp [pairedTrace,trace_one_yes]
  initial Y z := by
    have : Nonempty C.Num := ⟨C.zero⟩
    rw [queryAt,C.paired_compiled]
    simp [pairedTrace,C.succ_ne_zero,trace_one_yes]
  advance Y r z := by
    have d : C.unary Primrec.pred (C.succ r) = r :=
      (C.localRules rfl).predecessor r C.zero C.zero C.zero
    rw [queryAt,C.paired_compiled]
    simp only [pairedTrace,left_pair,right_pair,ite_eq_right (C.succ_ne_zero _),d,emit_iff]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
