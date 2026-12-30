module

public import Idempotent_Ultrafilters.SecondEquivalence
public import Idempotent_Ultrafilters.JumpTranslation

/-! # Calibration by two families of oracle computations

The projection and update tests concern only special programs. They are
not a hypothesis about all computations in a nonstandard structure.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal.Jump.Verification
open scoped Classical

variable (C : Frame false)

abbrev Transition := (C.Num → Prop) → C.Num → Prop

def Towers (F : C.Transition) :=
  ∀ b : C.Real, ∃ t : C.Real,
    (∀ z, C.column t C.zero z ↔ C.read b z = C.zero) ∧
    ∀ r z, C.column t (C.succ r) z ↔ F (C.column t r) z

structure Access (F : C.Transition) where
  project : C.Num → C.Num
  stage : C.Num → C.Num → C.Num
  first : Poly C [N] fun e => project e.2
  later : Poly C [N,N] fun e => stage e.1.2 e.2
  projects : ∀ Y i, F Y (project i) ↔ ∃ w, Y (C.pair i w)
  initial : ∀ Y z, F Y (stage C.zero z) ↔ Y (C.right z)
  advance : ∀ Y r z, F Y (stage (C.succ r) z) ↔ C.update.eval (Y ∘ stage r) z

theorem generates [C.SyntaxLaws] (h : C.SatAll) (F : C.Transition)
    (p : Op C) (e : ∀ Y z, p.eval Y z ↔ F Y z) : C.Towers F := by
  have proj : C.Projects := ⟨C.project_of_sat h⟩
  intro b
  obtain ⟨t,r,s⟩ := p.table proj h.iterations (A := fun i => C.read b i = C.zero)
    (Numeric.zero (Poly.read b Poly.last))
  exact ⟨t,r,fun i z => (s i z).trans (e _ z)⟩

variable {C} {F : C.Transition}

theorem Access.projection (a : C.Access F) (h : C.Towers F) : C.Projects := by
  constructor
  intro f
  obtain ⟨t,b,s⟩ := h f
  obtain ⟨g,hg⟩ := Poly.to_function (f := fun i =>
    C.read t (C.pair (C.succ C.zero) (a.project i)))
    (Poly.read t ((Poly.const (C.succ C.zero)).pair a.first))
  refine ⟨g,fun i => ?_⟩
  rw [hg]
  exact (s C.zero (a.project i)).trans ((a.projects _ i).trans (exists_congr fun _ => b _))

theorem Access.sat [C.DomainLaws] (a : C.Access F) (h : C.Towers F) : C.SatAll := by
  intro b
  obtain ⟨t,base,step⟩ := h b
  let Y := fun r z => C.column t (C.succ r) (a.stage r z)
  have y : C.Binary Y := Numeric.column t Poly.last.wk.succ a.later
  exact satisfaction_of_rows (a.projection h) y
    ⟨fun z => (step C.zero _).trans ((a.initial _ z).trans (base _)),
      fun r z => (step (C.succ r) _).trans (a.advance _ r z)⟩

variable (C)

def specialized (e : C.Num) := ∃ c a, e = C.binary indexNat_pr c a

/-- The specialized instruction ignores the input. Otherwise specialize
at zero, and run the resulting instruction at its own address. -/
def fixedTransition (Y : C.Num → Prop) (z : C.Num) :=
  (C.specialized z → C.jump Y step z) ∧
  (¬ C.specialized z → C.jump Y step (C.binary indexNat_pr z C.zero))

theorem fixed_generate [C.SyntaxLaws] (h : C.SatAll) : C.Towers C.fixedTransition := by
  have p : C.Projects := ⟨C.project_of_sat h⟩
  have test : Numeric C [N] (fun e => C.specialized e.2) := by
    apply Numeric.ex p
    apply Numeric.ex p
    exact Numeric.eq Poly.last.wk.wk (Poly.last.wk.binary indexNat_pr Poly.last)
  let j := Op.ofJump C step
  let k := Op.pre (fun z => C.binary indexNat_pr z C.zero)
    (Poly.last.binary indexNat_pr (Poly.const C.zero)) j
  apply C.generates h _ (Op.branch C.specialized test j k)
  intro Y z
  rw [Op.eval_branch]
  by_cases t : C.specialized z <;> simp [t,j,k,Op.eval,Op.eval_ofJump,fixedTransition]

theorem fixed_on_program (Y : C.Num → Prop) (c a : C.Num) :
    C.fixedTransition Y (C.binary indexNat_pr c a) ↔
      C.jump Y step (C.binary indexNat_pr c a) := by
  have k : C.specialized (C.binary indexNat_pr c a) := ⟨_,_,rfl⟩
  simp only [fixedTransition,k,true_implies,not_true_eq_false,false_implies,and_true]

noncomputable def fixedAccess [l : C.JumpLaws] [C.ShortTraces] : C.Access C.fixedTransition where
  project := C.binary indexNat_pr (C.numeral projector.code)
  stage := C.atStage (C.numeral stageMachine.code)
  first := (Poly.const _).binary indexNat_pr Poly.last
  later := (Poly.const _).binary indexNat_pr
    ((Poly.const _).pair (Poly.last.wk.pair Poly.last))
  projects Y i := (C.fixed_on_program Y _ _).trans <|
    (projector.generate C (List.forall_mem_append.mp l.checks).1 Y i).trans <|
      exists_congr fun w => C.trace_one_yes _ (C.pair i w)
  initial Y z := (C.fixed_on_program Y _ _).trans <|
    (C.stage_program Y C.zero z).trans (C.stage_base Y _ z)
  advance Y r z := (C.fixed_on_program Y _ _).trans <|
    (C.stage_program Y (C.succ r) z).trans (C.stage_succ Y _ r z)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
