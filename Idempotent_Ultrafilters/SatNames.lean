module

public import Idempotent_Ultrafilters.SatBuild

/-! # Reading unary predicates at canonical one-variable assignments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} {A : C.Num → Prop} {T : C.Real}

variable {Γ : Ctx} {k : C.Num} {Y : C.Num → Prop}

/-- The choice of the values at all other variables is immaterial for
a formula naming a unary predicate. -/
def single (C : Frame indexed) (z : C.Num) := C.put C.zero C.zero z

def named (T : C.Real) (k z : C.Num) := C.satAt T k (C.single z)

theorem names.named_iff [C.SyntaxLaws] (a : names T k Y) (z : C.Num) : named T k z ↔ Y z := by
  rw [named,a (C.single z),single,rd_put_eq]

theorem names.canonical [C.SyntaxLaws] (a : names T k Y) : names T k (named T k) :=
  fun s => (a s).trans (a.named_iff _).symm

theorem sat_test {f g : Args C Γ → C.Num} (T : C.Real) (a : Poly C Γ f)
    (b : Poly C Γ g) : Numeric C Γ fun e => C.satAt T (f e) (g e) :=
  Numeric.column T a (a.trim b)

theorem canonical_test (T : C.Real) (hu : C.Projects) {f : Args C Γ → C.Num}
    (a : Poly C Γ f) :
    Numeric C Γ fun e => names T (f e) (named T (f e)) := by
  unfold names
  apply Numeric.all hu
  exact (sat_test T a.wk Poly.last).iff (sat_test T a.wk
    ((Poly.const C.zero).put (.const C.zero) (Poly.last.rd (.const C.zero))))

def firstCode (C : Frame indexed) := C.pair (C.numeral 2) (C.unary SatLang.var_pr C.zero)

theorem Clauses.initial [C.SyntaxLaws] (h : C.Clauses A T) :
    names T C.firstCode A := by
  intro s
  refine (h.pred _ _ _ (.inl rfl)).trans ?_
  rw [tv_var]

def NamedOracles (C : Frame indexed) : Prop :=
  ∀ a : C.Real, ∃ A T p, C.Clauses A T ∧ names T p (fun n => C.read a n = C.zero)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
