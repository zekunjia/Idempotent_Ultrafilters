module

public import Idempotent_Ultrafilters.LambdaCompileAddress
public import Idempotent_Ultrafilters.ProgramAppend
public import Idempotent_Ultrafilters.LambdaIteration
public import Idempotent_Ultrafilters.LambdaNumericOrder
public import Idempotent_Ultrafilters.LambdaTwins

/-! # Binary prefixes of arbitrary internal length by numerical recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

variable {C : Chain .recursion}

theorem prefixes (C : Chain .recursion) (X : Elem C R) :
    ∃ t : Elem C R, apply C t C.zero = C.zero ∧ ∀ n,
      apply C t (C.succ n) = C.programs.appendDigit (apply C t n) (apply C X n) := by
  have p : Poly C [N,N] (fun v => C.programs.appendDigit v.2 (apply C X v.1.2)) :=
    Poly.last.runTwo PRCode.appendDigit
      ((Poly.const X).app Poly.last.wk)
  obtain ⟨f,d,e⟩ := p.curry
  obtain ⟨g,_,r⟩ := d.curry
  refine ⟨C.recurse C.zero (g ()),C.recurse_zero _ _,fun i => ?_⟩
  rw [C.recurse_succ,r () i]
  exact e ((),i) _

theorem exists_prefix {X : Elem C R} (hx : C.labelsFrame.Bits X) (n : C.Num) :
    ∃ p : C.Num, C.labelsFrame.len p = n ∧ C.labelsFrame.Along p X := by
  obtain ⟨t,a,b⟩ := prefixes C X
  have d := C.programs_arithmetic
  have hb (j : C.Num) : C.programs.Le (apply C X j) C.programs.one :=
    (le_program C _ _).mp (hx j)
  have v : Frame.Poly C.labelsFrame [N] (fun e => apply C t e.2) :=
    Frame.Poly.read (C := C.labelsFrame) t Frame.Poly.last
  have l : ∀ j, C.labelsFrame.len (apply C t j) = j := by
    apply Frame.Numeric.induct (C := C.labelsFrame) (P := fun j => C.labelsFrame.len (apply C t j) = j)
      (Frame.Numeric.eq v.len Frame.Poly.last)
    · rw [a]
      rw [len_program]; exact d.empty_length
    · intro j ih
      rw [b,len_program,d.append_len _ (hb j),← len_program C,ih]
      rfl
  refine ⟨apply C t n,l n,?_⟩
  intro i hi
  rw [l] at hi
  have eq : ∀ j, C.labelsFrame.LT i j → apply C X i = C.labelsFrame.bit (apply C t j) i := by
    apply Frame.Numeric.induct (C := C.labelsFrame) (P := fun j =>
      C.labelsFrame.LT i j → apply C X i = C.labelsFrame.bit (apply C t j) i)
      (((Frame.Poly.const i).lt Frame.Poly.last).imp
        (Frame.Numeric.eq (Frame.Poly.const _) (v.bit (Frame.Poly.const i))))
    · exact fun e => (e (C.labelsFrame.zero_le i)).elim
    intro j ih h
    rw [b]
    have le := (d.lt_succ_iff i j).mp ((lt_program C _ _).mp h)
    by_cases e : i = j
    · subst j
      have y := d.append_last (apply C t i) (hb i)
      rw [← len_program C,l] at y
      rw [bit_program]
      exact y.symm
    have a' := d.lt_of_ne le e
    apply (ih ((lt_program C _ _).mpr a')).trans
    rw [bit_program]
    exact (d.append_old _ (hb j) (by rw [← len_program C,l]; exact a')).symm
  exact eq _ hi

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
